// Ternary-weight matrix-vector / matrix-matrix product: kernel shoot-out (scouting benchmark).
// y[r] = sum_k W[r][k] * x[k],  W in {-1,0,1}^(N x K), x int8 in [-127,127], y int32.
// Every kernel is checked bit-for-bit against the scalar reference before it is timed.
// Kernels:
//   dense_i8      : int8 weights, plain C loop (compiler auto-vectorised)
//   i2s_avx2      : 2 bits/weight, VPMADDUBSW (the "multiply-add" design of bitnet.cpp I2_S)
//   i2s_vnni512   : 2 bits/weight, AVX-512 VNNI VPDPBUSD
//   lut5_avx512   : 5 trits/byte (1.6 bpw), 122-entry int16 table in 4 zmm, VPERMT2W lookups
//                   (re-implementation of the published "5 trits per byte" design; not ours)
//   batched: vnni512 x4 columns sharing the unpack, and a "table of vectors" (Four-Russians) GEMM
// build: gcc -O3 -march=native -o tern_bench tern_bench.c
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static uint64_t rs=88172645463325252ULL;
static inline uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}

static int N=4096,K=4096;

// ---------- reference
static void ref_mv(const int8_t*W,const int8_t*x,int32_t*y){
  for(int r=0;r<N;r++){int32_t s=0;const int8_t*w=W+(size_t)r*K;for(int k=0;k<K;k++)s+=w[k]*x[k];y[r]=s;}
}
// ---------- 2-bit packing: block of BW bytes holds 4*BW weights; byte j has weights j, j+BW, j+2BW, j+3BW
static uint8_t*pack2(const int8_t*W,int BW){
  size_t rowbytes=K/4;uint8_t*P=aligned_alloc(64,(size_t)N*rowbytes);memset(P,0,(size_t)N*rowbytes);
  for(int r=0;r<N;r++)for(int k=0;k<K;k++){int blk=k/(4*BW),o=k%(4*BW);int j=o%BW,q=o/BW;
    P[(size_t)r*rowbytes+blk*BW+j]|=(uint8_t)((W[(size_t)r*K+k]+1)<<(2*q));}
  return P;
}
__attribute__((target("avx2")))
static void i2s_avx2(const uint8_t*P,const int8_t*x,int32_t*y){
  const __m256i m3=_mm256_set1_epi8(3),one=_mm256_set1_epi16(1);
  int32_t sx=0;for(int k=0;k<K;k++)sx+=x[k];
  size_t rowbytes=K/4;
  for(int r=0;r<N;r++){
    const uint8_t*p=P+(size_t)r*rowbytes;__m256i acc=_mm256_setzero_si256();
    for(int b=0;b<K/128;b++){
      __m256i v=_mm256_loadu_si256((const __m256i*)(p+32*b));const int8_t*xb=x+128*b;
      __m256i w0=_mm256_and_si256(v,m3),w1=_mm256_and_si256(_mm256_srli_epi16(v,2),m3);
      __m256i w2=_mm256_and_si256(_mm256_srli_epi16(v,4),m3),w3=_mm256_and_si256(_mm256_srli_epi16(v,6),m3);
      __m256i s=_mm256_maddubs_epi16(w0,_mm256_loadu_si256((const __m256i*)xb));
      s=_mm256_add_epi16(s,_mm256_maddubs_epi16(w1,_mm256_loadu_si256((const __m256i*)(xb+32))));
      s=_mm256_add_epi16(s,_mm256_maddubs_epi16(w2,_mm256_loadu_si256((const __m256i*)(xb+64))));
      s=_mm256_add_epi16(s,_mm256_maddubs_epi16(w3,_mm256_loadu_si256((const __m256i*)(xb+96))));
      acc=_mm256_add_epi32(acc,_mm256_madd_epi16(s,one));
    }
    __m128i h=_mm_add_epi32(_mm256_castsi256_si128(acc),_mm256_extracti128_si256(acc,1));
    h=_mm_add_epi32(h,_mm_shuffle_epi32(h,0x4e));h=_mm_add_epi32(h,_mm_shuffle_epi32(h,0xb1));
    y[r]=_mm_cvtsi128_si32(h)-sx;
  }
}
static void i2s_vnni512(const uint8_t*P,const int8_t*x,int32_t*y){
  const __m512i m3=_mm512_set1_epi8(3);
  int32_t sx=0;for(int k=0;k<K;k++)sx+=x[k];
  size_t rowbytes=K/4;
  for(int r=0;r<N;r++){
    const uint8_t*p=P+(size_t)r*rowbytes;__m512i a0=_mm512_setzero_si512(),a1=a0;
    for(int b=0;b<K/256;b++){
      __m512i v=_mm512_loadu_si512(p+64*b);const int8_t*xb=x+256*b;
      a0=_mm512_dpbusd_epi32(a0,_mm512_and_si512(v,m3),_mm512_loadu_si512(xb));
      a1=_mm512_dpbusd_epi32(a1,_mm512_and_si512(_mm512_srli_epi16(v,2),m3),_mm512_loadu_si512(xb+64));
      a0=_mm512_dpbusd_epi32(a0,_mm512_and_si512(_mm512_srli_epi16(v,4),m3),_mm512_loadu_si512(xb+128));
      a1=_mm512_dpbusd_epi32(a1,_mm512_srli_epi16(_mm512_andnot_si512(_mm512_set1_epi8(0x3f),v),6),_mm512_loadu_si512(xb+192));
    }
    y[r]=_mm512_reduce_add_epi32(_mm512_add_epi32(a0,a1))-sx;
  }
}
// ---------- 5 trits per byte
static int G;                 // number of groups = ceil(K/5)
static int16_t DIG[5][128];   // DIG[t][m] = t-th balanced-ternary digit of m (0..121)
static int8_t*pack5(const int8_t*W){
  G=(K+4)/5;int8_t*P=aligned_alloc(64,(size_t)G*N);
  for(int g=0;g<G;g++)for(int r=0;r<N;r++){int v=0;for(int t=0;t<5;t++){int k=5*g+t;v=3*v+(k<K?W[(size_t)r*K+k]:0);}P[(size_t)g*N+r]=(int8_t)v;}
  for(int m=0;m<128;m++){int v=m;for(int t=4;t>=0;t--){int d=((v%3)+3)%3;if(d==2)d=-1;DIG[t][m]=(m<122)?d:0;v=(v-d)/3;}}
  return P;
}
static void lut5_avx512(const int8_t*P,const int8_t*x,int32_t*y,int16_t*acc){
  const __m512i c64=_mm512_set1_epi16(64),zero=_mm512_setzero_si512();
  memset(acc,0,sizeof(int16_t)*N);int first=1,pending=0;
  for(int g=0;g<G;g++){
    __m512i T[4];
    for(int q=0;q<4;q++){__m512i s=zero;
      for(int t=0;t<5;t++){int k=5*g+t;int a=k<K?x[k]:0;
        s=_mm512_add_epi16(s,_mm512_mullo_epi16(_mm512_loadu_si512(&DIG[t][32*q]),_mm512_set1_epi16((short)a)));}
      T[q]=s;}
    const int8_t*p=P+(size_t)g*N;
    for(int r=0;r<N;r+=32){
      __m512i v=_mm512_cvtepi8_epi16(_mm256_loadu_si256((const __m256i*)(p+r)));
      __mmask32 neg=_mm512_movepi16_mask(v);__m512i m=_mm512_abs_epi16(v);
      __mmask32 hi=_mm512_test_epi16_mask(m,c64);
      __m512i r0=_mm512_permutex2var_epi16(T[0],m,T[1]),r1=_mm512_permutex2var_epi16(T[2],m,T[3]);
      __m512i s=_mm512_mask_blend_epi16(hi,r0,r1);
      s=_mm512_mask_sub_epi16(s,neg,zero,s);
      _mm512_storeu_si512(acc+r,_mm512_add_epi16(_mm512_loadu_si512(acc+r),s));
    }
    if(++pending==51||g==G-1){
      for(int r=0;r<N;r+=16){__m512i w=_mm512_cvtepi16_epi32(_mm256_loadu_si256((const __m256i*)(acc+r)));
        if(!first)w=_mm512_add_epi32(w,_mm512_loadu_si512(y+r));_mm512_storeu_si512(y+r,w);}
      memset(acc,0,sizeof(int16_t)*N);first=0;pending=0;
    }
  }
}
// ---------- batched (B columns of activations, X[b][k]); Y[r][b]
#define B 32
static void vnni_x4(const uint8_t*P,const int8_t*X,int32_t*Y){
  const __m512i m3=_mm512_set1_epi8(3);size_t rowbytes=K/4;int32_t sx[B];
  for(int b=0;b<B;b++){int32_t s=0;for(int k=0;k<K;k++)s+=X[(size_t)b*K+k];sx[b]=s;}
  for(int r=0;r<N;r++){const uint8_t*p=P+(size_t)r*rowbytes;
    for(int b0=0;b0<B;b0+=4){
      const int8_t*x0=X+(size_t)b0*K,*x1=x0+K,*x2=x1+K,*x3=x2+K;
      __m512i a0=_mm512_setzero_si512(),a1=a0,a2=a0,a3=a0;
      for(int blk=0;blk<K/256;blk++){
        __m512i v=_mm512_loadu_si512(p+64*blk);
        for(int q=0;q<4;q++){__m512i w=_mm512_and_si512(_mm512_srli_epi16(v,2*q),m3);if(q==3)w=_mm512_srli_epi16(_mm512_andnot_si512(_mm512_set1_epi8(0x3f),v),6);
          int o=256*blk+64*q;
          a0=_mm512_dpbusd_epi32(a0,w,_mm512_loadu_si512(x0+o));a1=_mm512_dpbusd_epi32(a1,w,_mm512_loadu_si512(x1+o));
          a2=_mm512_dpbusd_epi32(a2,w,_mm512_loadu_si512(x2+o));a3=_mm512_dpbusd_epi32(a3,w,_mm512_loadu_si512(x3+o));}
      }
      Y[(size_t)r*B+b0]=_mm512_reduce_add_epi32(a0)-sx[b0];Y[(size_t)r*B+b0+1]=_mm512_reduce_add_epi32(a1)-sx[b0+1];
      Y[(size_t)r*B+b0+2]=_mm512_reduce_add_epi32(a2)-sx[b0+2];Y[(size_t)r*B+b0+3]=_mm512_reduce_add_epi32(a3)-sx[b0+3];
    }
  }
}
// table of vectors: T[v+121] is the zmm of B int16 dot products of trit pattern v with the group's 5 activation rows
static void fr5_batched(const int8_t*P,const int8_t*X,int32_t*Y,int16_t*acc,int16_t*T){
  memset(acc,0,sizeof(int16_t)*(size_t)N*B);int pending=0,first=1;
  for(int g=0;g<G;g++){
    // build: T over all 243 patterns by base-3 recursion (242 vector adds)
    __m512i A[5];
    for(int t=0;t<5;t++){int16_t tmp[B];int k=5*g+t;for(int b=0;b<B;b++)tmp[b]=k<K?X[(size_t)b*K+k]:0;A[t]=_mm512_loadu_si512(tmp);}
    _mm512_storeu_si512(T+121*B,_mm512_setzero_si512());
    int span=1,step=1;   // digits from least significant (t=4) up
    for(int t=4;t>=0;t--){
      for(int v=-(span/2);v<=span/2;v++){__m512i c=_mm512_loadu_si512(T+(size_t)(121+v)*B);
        _mm512_storeu_si512(T+(size_t)(121+v+step)*B,_mm512_add_epi16(c,A[t]));
        _mm512_storeu_si512(T+(size_t)(121+v-step)*B,_mm512_sub_epi16(c,A[t]));}
      span*=3;step*=3;
    }
    const int8_t*p=P+(size_t)g*N;
    for(int r=0;r<N;r++){
      __m512i s=_mm512_loadu_si512(T+(size_t)(121+p[r])*B);
      _mm512_storeu_si512(acc+(size_t)r*B,_mm512_add_epi16(_mm512_loadu_si512(acc+(size_t)r*B),s));
    }
    if(++pending==51||g==G-1){
      for(size_t i=0;i<(size_t)N*B;i+=16){__m512i w=_mm512_cvtepi16_epi32(_mm256_loadu_si256((const __m256i*)(acc+i)));
        if(!first)w=_mm512_add_epi32(w,_mm512_loadu_si512(Y+i));_mm512_storeu_si512(Y+i,w);}
      memset(acc,0,sizeof(int16_t)*(size_t)N*B);first=0;pending=0;
    }
  }
}

#define TIME(label,call,reps,ops) do{double best=1e9;for(int it=0;it<reps;it++){double t0=now();call;double t=now()-t0;if(t<best)best=t;} \
  printf("%-28s %9.3f ms  %8.1f Gop/s  %s\n",label,best*1e3,(ops)/best*1e-9,ok?"bit-exact":"MISMATCH");}while(0)

int main(int argc,char**argv){
  if(argc>1)N=atoi(argv[1]);if(argc>2)K=atoi(argv[2]);
  int pz=argc>3?atoi(argv[3]):33;   // percent zeros
  if(K%256){fprintf(stderr,"K must be a multiple of 256\n");return 1;}
  int8_t*W=aligned_alloc(64,(size_t)N*K);
  for(size_t i=0;i<(size_t)N*K;i++){int u=rnd()%100;W[i]=u<pz?0:((rnd()&1)?1:-1);}
  int8_t*X=aligned_alloc(64,(size_t)B*K);for(size_t i=0;i<(size_t)B*K;i++)X[i]=(int8_t)((int)(rnd()%255)-127);
  int32_t*yr=aligned_alloc(64,sizeof(int32_t)*N),*y=aligned_alloc(64,sizeof(int32_t)*N);
  uint8_t*P32=pack2(W,32),*P64=pack2(W,64);int8_t*P5=pack5(W);
  int16_t*acc=aligned_alloc(64,sizeof(int16_t)*(size_t)N*B);int16_t*T=aligned_alloc(64,sizeof(int16_t)*243*B);
  printf("N=%d K=%d zeros=%d%%  matvec ops=%.1fM  (single thread, min over reps)\n",N,K,pz,(double)N*K*1e-6);
  double ops=(double)N*K;int ok=1;
  ref_mv(W,X,yr);
  TIME("dense_i8 (autovec)",ref_mv(W,X,y),7,ops);
  i2s_avx2(P32,X,y);ok=!memcmp(y,yr,4*N);TIME("i2s_avx2 (maddubs, 2bpw)",i2s_avx2(P32,X,y),25,ops);
  i2s_vnni512(P64,X,y);ok=!memcmp(y,yr,4*N);TIME("i2s_vnni512 (2bpw)",i2s_vnni512(P64,X,y),25,ops);
  lut5_avx512(P5,X,y,acc);ok=!memcmp(y,yr,4*N);TIME("lut5_avx512 (1.6bpw)",lut5_avx512(P5,X,y,acc),25,ops);
  // batched
  int32_t*Yr=aligned_alloc(64,sizeof(int32_t)*(size_t)N*B),*Y=aligned_alloc(64,sizeof(int32_t)*(size_t)N*B);
  for(int b=0;b<B;b++){ref_mv(W,X+(size_t)b*K,y);for(int r=0;r<N;r++)Yr[(size_t)r*B+b]=y[r];}
  printf("batched: B=%d columns, ops=%.1fM\n",B,ops*B*1e-6);
  vnni_x4(P64,X,Y);ok=!memcmp(Y,Yr,4*(size_t)N*B);TIME("vnni512 x4-shared (2bpw)",vnni_x4(P64,X,Y),7,ops*B);
  fr5_batched(P5,X,Y,acc,T);ok=!memcmp(Y,Yr,4*(size_t)N*B);TIME("table-of-vectors g=5",fr5_batched(P5,X,Y,acc,T),7,ops*B);
  return 0;
}
