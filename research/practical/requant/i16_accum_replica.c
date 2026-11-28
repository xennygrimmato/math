// REPLICA (our own code, not the upstream binary) of the accumulation schedule read in the AVX2
// path of a shipped ternary multiply-add kernel (function ggml_vec_dot_i2_i8_s_1x1 of
// src/ggml-bitnet-mad.cpp in the bitnet.cpp repository, as fetched on 2026-11-28, sha256
// 1fc593af...603d4863): per 4096 elements, 32 iterations each add four VPMADDUBSW results into ONE
// int16 accumulator (VPADDW), and only then widen with VPMADDWD.  One int16 lane therefore holds a
// sum of 256 products code*y, code = weight+1 in {0,1,2}, y int8:  bound 256*2*127 = 65024 > 32767.
// This program measures when the replica disagrees with the exact sum.  It is evidence about the
// SCHEDULE; whether the upstream build misbehaves must be confirmed on the upstream code itself.
// build: gcc -O2 -mavx2 -o i16_accum_replica i16_accum_replica.c
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
enum{N=4096};
static uint64_t rs=0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static uint8_t codes[N],packed[N/4];static int8_t y[N];

static long kernel(int flush_every){   // flush_every = 32 reproduces the schedule; 8 is always safe
  const __m256i mask=_mm256_set1_epi8(3),one16=_mm256_set1_epi16(1);
  __m256i accu=_mm256_setzero_si256(),a16=_mm256_setzero_si256();
  for(int j=0;j<N/128;j++){
    __m256i x3=_mm256_loadu_si256((const __m256i*)(packed+32*j));
    __m256i x2=_mm256_srli_epi16(x3,2),x1=_mm256_srli_epi16(x3,4),x0=_mm256_srli_epi16(x3,6);
    x3=_mm256_and_si256(x3,mask);x2=_mm256_and_si256(x2,mask);x1=_mm256_and_si256(x1,mask);x0=_mm256_and_si256(x0,mask);
    const int8_t*py=y+128*j;
    x0=_mm256_maddubs_epi16(x0,_mm256_loadu_si256((const __m256i*)py));
    x1=_mm256_maddubs_epi16(x1,_mm256_loadu_si256((const __m256i*)(py+32)));
    x2=_mm256_maddubs_epi16(x2,_mm256_loadu_si256((const __m256i*)(py+64)));
    x3=_mm256_maddubs_epi16(x3,_mm256_loadu_si256((const __m256i*)(py+96)));
    a16=_mm256_add_epi16(a16,_mm256_add_epi16(x0,x1));a16=_mm256_add_epi16(a16,_mm256_add_epi16(x2,x3));
    if((j+1)%flush_every==0){accu=_mm256_add_epi32(accu,_mm256_madd_epi16(a16,one16));a16=_mm256_setzero_si256();}
  }
  int32_t t[8];_mm256_storeu_si256((__m256i*)t,accu);long s=0;for(int i=0;i<8;i++)s+=t[i];return s;
}
static void run(const char*label){
  for(int i=0;i<N/4;i++)packed[i]=0;
  for(int k=0;k<N;k++){int blk=k/128,o=k%128,j=o%32,q=o/32;packed[blk*32+j]|=(uint8_t)(codes[k]<<(6-2*q));}
  long ref=0;for(int k=0;k<N;k++)ref+=(long)codes[k]*y[k];
  long a=kernel(32),b=kernel(8);
  printf("%-52s exact=%8ld  flush32=%8ld (%s, diff %7ld)  flush8=%8ld (%s)\n",label,ref,a,a==ref?"ok":"WRONG",a-ref,b,b==ref?"ok":"WRONG");
}
int main(void){
  for(int k=0;k<N;k++){codes[k]=rnd()%3;y[k]=(int8_t)((int)(rnd()%255)-127);}
  run("random weights, y uniform in [-127,127]");
  for(int k=0;k<N;k++)y[k]=127;
  run("random weights, y = 127 everywhere");
  for(int k=0;k<N;k++)y[k]=(int8_t)(112+rnd()%16);
  run("random weights, y uniform in [112,127]");
  for(int k=0;k<N;k++)y[k]=(int8_t)(96+rnd()%32);
  run("random weights, y uniform in [96,127]");
  for(int k=0;k<N;k++)y[k]=(int8_t)-(int)(112+rnd()%16);
  run("random weights, y uniform in [-127,-112]");
  for(int k=0;k<N;k++){codes[k]=2;y[k]=63;}
  run("all weights +1, y = 63 (256*2*63 = 32256)");
  for(int k=0;k<N;k++)y[k]=64;
  run("all weights +1, y = 64 (256*2*64 = 32768)");
  // how often for random weights and constant y=c ?
  for(int c=100;c<=127;c+=9){int bad=0;for(int rep=0;rep<2000;rep++){for(int k=0;k<N;k++){codes[k]=rnd()%3;y[k]=(int8_t)c;}
      for(int i=0;i<N/4;i++)packed[i]=0;
      for(int k=0;k<N;k++){int blk=k/128,o=k%128,j=o%32,q=o/32;packed[blk*32+j]|=(uint8_t)(codes[k]<<(6-2*q));}
      long ref=0;for(int k=0;k<N;k++)ref+=(long)codes[k]*y[k];bad+=kernel(32)!=ref;}
    printf("random weights (1/3 each), y = %d everywhere: wrong in %d of 2000 trials\n",c,bad);}
  return 0;
}
