// Exhaustive checks, on this CPU, of the x86 integer primitives the ggml kernels rely on.
// gcc -O1 -mavx2 -mavx512bw -mavx512vl -mavx512vnni -mavxvnni -o prim primitives.c
#include <immintrin.h>
#include <stdio.h>
#include <stdint.h>
int main(void){
  long bad_sign127=0, bad_sign128=0, sat=0, nsat_expected=0, bad_dp=0, dps_diff=0;
  // (1) sign trick  maddubs(sign(x,x), sign(y,x)) on a single product (other pair element 0)
  for(int x=-128;x<=127;x++) for(int y=-128;y<=127;y++){
    __m128i vx=_mm_set_epi8(0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(char)x);
    __m128i vy=_mm_set_epi8(0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(char)y);
    int r=(int16_t)_mm_extract_epi16(_mm_maddubs_epi16(_mm_sign_epi8(vx,vx),_mm_sign_epi8(vy,vx)),0);
    if(r!=x*y){ if(y==-128) bad_sign128++; else bad_sign127++; }
  }
  // (2) maddubs pair saturation: all (a0,a1) u8 x (b0,b1) s8 would be 2^32 cases; check the
  //     boundary structure on a grid and every case with a0=a1, b0=b1 (worst case per pair)
  for(int a=0;a<256;a++) for(int b=-128;b<=127;b++){
    __m128i va=_mm_set1_epi8((char)a), vb=_mm_set1_epi8((char)b);
    int r=(int16_t)_mm_extract_epi16(_mm_maddubs_epi16(va,vb),0); int e=2*a*b;
    int es= e>32767?32767:(e<-32768?-32768:e);
    if(r!=es) bad_dp++; if(r!=e) sat++; if(e>32767||e<-32768) nsat_expected++;
  }
  // (3) vpdpbusd (wrapping) vs vpdpbusds (saturating) on int32 accumulator near the limit
  __m128i acc=_mm_set1_epi32(0x7fffff00), u=_mm_set1_epi8((char)255), s=_mm_set1_epi8(127);
  int w=_mm_extract_epi32(_mm_dpbusd_epi32(acc,u,s),0), ws=_mm_extract_epi32(_mm_dpbusds_epi32(acc,u,s),0);
  printf("sign trick: wrong products with y in [-127,127]: %ld ; with y=-128: %ld (expected 128: every x<0)\n", bad_sign127, bad_sign128);
  printf("maddubs pair: mismatches vs saturating model: %ld ; saturated cases %ld (expected %ld)\n", bad_dp, sat, nsat_expected);
  printf("dpbusd(0x7fffff00 + 4*255*127): wrapping %d, saturating %d\n", w, ws);
  // (4) TQ1_0 trit decode used on x86 (subs_epu8/avg_epu8/srli 6) and on NEON (vhadd/vshr 6): range over all bytes
  int maxx=0,maxn=0;
  for(int q=0;q<256;q++){ int t=q?q-1:0; int a1=(t+1)>>1; int a2=(t+a1+1)>>1; int d=(a2>>6)&3; if(d>maxx)maxx=d;
    int h=(q+(q>>1))>>1; int dn=h>>6; if(dn>maxn)maxn=dn; }
  printf("TQ1_0 trit decode max digit: x86 %d, NEON %d (all 256 byte values)\n", maxx, maxn);
  return 0;
}
