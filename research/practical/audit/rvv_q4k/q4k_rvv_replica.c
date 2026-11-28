// Replica (our own code) of llama.cpp Q4_K x Q8_K dot product as executed by the RVV VLEN>=256
// path ggml_vec_dot_q4_K_q8_K_vl256 (llama.cpp 115deee8, ggml/src/ggml-cpu/arch/riscv/quants.c
// lines 1975-2062), with RVV semantics emulated in scalar C:
//   __riscv_vwmul_vv_i16m2  : int8 x int8 -> int16, exact
//   __riscv_vredsum_vs_i16m2_i16m1 : sum at SEW=16, wraps modulo 2^16 (RVV spec, 14.1)
//   __riscv_vmv_x_s_i16m1_i16 : element 0 as int16
// The quantisers are transcriptions of quantize_row_q4_K_ref / quantize_row_q8_K_ref
// (ggml/src/ggml-quants.c lines 808-887, 1467-1537, 2785-2820). No upstream code is compiled.
// Build: gcc -O2 -march=native -o q4k q4k_rvv_replica.c -lm
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <stdlib.h>
#include <stdbool.h>
#include <immintrin.h>
#define QK_K 256
#define MIN(a,b) ((a)<(b)?(a):(b))
#define MAX(a,b) ((a)>(b)?(a):(b))
typedef struct { uint16_t d, dmin; uint8_t scales[12]; uint8_t qs[QK_K/2]; } block_q4_K;
typedef struct { float d; int8_t qs[QK_K]; int16_t bsums[QK_K/16]; } block_q8_K;
static float h2f(uint16_t h){ return _cvtsh_ss(h); }
static uint16_t f2h(float f){ return _cvtss_sh(f, 0); }
static inline int nearest_int(float fval){ float val=fval+12582912.f; int i; memcpy(&i,&val,4); return (i&0x007fffff)-0x00400000; }

static float make_qkx2_quants(int n,int nmax,const float*x,const float*weights,uint8_t*L,float*the_min,uint8_t*Laux,float rmin,float rdelta,int nstep,bool use_mad){
  float min=x[0],max=x[0],sum_w=weights[0],sum_x=sum_w*x[0];
  for(int i=1;i<n;++i){ if(x[i]<min)min=x[i]; if(x[i]>max)max=x[i]; float w=weights[i]; sum_w+=w; sum_x+=w*x[i]; }
  if(min>0)min=0;
  if(max==min){ for(int i=0;i<n;++i)L[i]=0; *the_min=-min; return 0.f; }
  float iscale=nmax/(max-min), scale=1/iscale, best_error=0;
  for(int i=0;i<n;++i){ int l=nearest_int(iscale*(x[i]-min)); L[i]=MAX(0,MIN(nmax,l)); float diff=scale*L[i]+min-x[i]; diff=use_mad?fabsf(diff):diff*diff; best_error+=weights[i]*diff; }
  if(nstep<1){ *the_min=-min; return scale; }
  for(int is=0;is<=nstep;++is){
    iscale=(rmin+rdelta*is+nmax)/(max-min);
    float sum_l=0,sum_l2=0,sum_xl=0;
    for(int i=0;i<n;++i){ int l=nearest_int(iscale*(x[i]-min)); l=MAX(0,MIN(nmax,l)); Laux[i]=l; float w=weights[i]; sum_l+=w*l; sum_l2+=w*l*l; sum_xl+=w*l*x[i]; }
    float D=sum_w*sum_l2-sum_l*sum_l;
    if(D>0){ float this_scale=(sum_w*sum_xl-sum_x*sum_l)/D, this_min=(sum_l2*sum_x-sum_l*sum_xl)/D;
      if(this_min>0){ this_min=0; this_scale=sum_xl/sum_l2; }
      float cur_error=0; for(int i=0;i<n;++i){ float diff=this_scale*Laux[i]+this_min-x[i]; diff=use_mad?fabsf(diff):diff*diff; cur_error+=weights[i]*diff; }
      if(cur_error<best_error){ for(int i=0;i<n;++i)L[i]=Laux[i]; best_error=cur_error; scale=this_scale; min=this_min; } }
  }
  *the_min=-min; return scale;
}
static void get_scale_min_k4(int j,const uint8_t*q,uint8_t*d,uint8_t*m){
  if(j<4){ *d=q[j]&63; *m=q[j+4]&63; } else { *d=(q[j+4]&0xF)|((q[j-4]>>6)<<4); *m=(q[j+4]>>4)|((q[j-0]>>6)<<4); } }
static void quantize_q4_K(const float*x,block_q4_K*y,int k){
  uint8_t L[QK_K],Laux[32]; float weights[32],mins[8],scales[8];
  for(int i=0;i<k/QK_K;i++){
    float max_scale=0,max_min=0;
    for(int j=0;j<8;++j){ float sum_x2=0; for(int l=0;l<32;++l) sum_x2+=x[32*j+l]*x[32*j+l]; float av_x=sqrtf(sum_x2/32);
      for(int l=0;l<32;++l) weights[l]=av_x+fabsf(x[32*j+l]);
      scales[j]=make_qkx2_quants(32,15,x+32*j,weights,L+32*j,&mins[j],Laux,-1.f,0.1f,20,false);
      if(scales[j]>max_scale)max_scale=scales[j]; if(mins[j]>max_min)max_min=mins[j]; }
    float inv_scale=max_scale>0?63.f/max_scale:0.f, inv_min=max_min>0?63.f/max_min:0.f;
    memset(y[i].scales,0,12);
    for(int j=0;j<8;++j){ uint8_t ls=nearest_int(inv_scale*scales[j]), lm=nearest_int(inv_min*mins[j]); ls=MIN(63,ls); lm=MIN(63,lm);
      if(j<4){ y[i].scales[j]=ls; y[i].scales[j+4]=lm; } else { y[i].scales[j+4]=(ls&0xF)|((lm&0xF)<<4); y[i].scales[j-4]|=((ls>>4)<<6); y[i].scales[j-0]|=((lm>>4)<<6); } }
    y[i].d=f2h(max_scale/63.f); y[i].dmin=f2h(max_min/63.f);
    uint8_t sc,m;
    for(int j=0;j<8;++j){ get_scale_min_k4(j,y[i].scales,&sc,&m); const float d=h2f(y[i].d)*sc; if(!d)continue; const float dm=h2f(y[i].dmin)*m;
      for(int ii=0;ii<32;++ii){ int l=nearest_int((x[32*j+ii]+dm)/d); l=MAX(0,MIN(15,l)); L[32*j+ii]=l; } }
    uint8_t*q=y[i].qs; for(int j=0;j<QK_K;j+=64){ for(int l=0;l<32;++l) q[l]=L[j+l]|(L[j+l+32]<<4); q+=32; }
    x+=QK_K; }
}
static void quantize_q8_K(const float*x,block_q8_K*y,int k){
  for(int i=0;i<k/QK_K;i++){ float max=0,amax=0; for(int j=0;j<QK_K;++j){ float ax=fabsf(x[j]); if(ax>amax){amax=ax;max=x[j];} }
    if(!amax){ y[i].d=0; memset(y[i].qs,0,QK_K); memset(y[i].bsums,0,32); x+=QK_K; continue; }
    const float iscale=-127.f/max; for(int j=0;j<QK_K;++j){ int v=nearest_int(iscale*x[j]); y[i].qs[j]=MIN(127,v); }
    for(int j=0;j<16;++j){ int s=0; for(int ii=0;ii<16;++ii) s+=y[i].qs[j*16+ii]; y[i].bsums[j]=s; }
    y[i].d=1/iscale; x+=QK_K; }
}
// mode 0: exact integer arithmetic (== ggml_vec_dot_q4_K_q8_K_generic up to float order)
// mode 1: RVV vl256 kernel (int16 wrapping reduction); mode 2: proposed fix (widening reduction)
static long n_wrapped;
static float dot_q4K(int n,const block_q4_K*x,const block_q8_K*y,int mode){
  static const uint32_t kmask1=0x3f3f3f3f,kmask2=0x0f0f0f0f,kmask3=0x03030303; uint32_t utmp[4];
  const uint8_t*scales=(const uint8_t*)&utmp[0]; const uint8_t*mins=(const uint8_t*)&utmp[2];
  float sumf=0;
  for(int i=0;i<n/QK_K;++i){
    const float d=y[i].d*h2f(x[i].d), dmin=y[i].d*h2f(x[i].dmin);
    memcpy(utmp,x[i].scales,12); utmp[3]=((utmp[2]>>4)&kmask2)|(((utmp[1]>>6)&kmask3)<<4);
    const uint32_t uaux=utmp[1]&kmask1; utmp[1]=(utmp[2]&kmask2)|(((utmp[0]>>6)&kmask3)<<4); utmp[2]=uaux; utmp[0]&=kmask1;
    int32_t p=0; for(int k=0;k<8;k++) p+=(int32_t)(int16_t)(y[i].bsums[2*k]+y[i].bsums[2*k+1])*mins[k];  // vadd i16 + vwmul i32
    sumf-=dmin*p;
    const uint8_t*q4=x[i].qs; const int8_t*q8=y[i].qs; int32_t sum_1=0,sum_2=0;
    for(int j=0;j<QK_K/64;++j){
      int32_t e0=0,e1=0; uint16_t r0=0,r1=0;
      for(int l=0;l<32;l++){ int16_t p0=(int16_t)((q4[l]&0xF)*q8[l]); int16_t p1=(int16_t)((q4[l]>>4)*q8[l+32]);
        e0+=p0; e1+=p1; r0=(uint16_t)(r0+(uint16_t)p0); r1=(uint16_t)(r1+(uint16_t)p1); }
      int32_t v0 = mode==1 ? (int16_t)r0 : e0, v1 = mode==1 ? (int16_t)r1 : e1;
      if(e0!=(int16_t)r0) n_wrapped++; if(e1!=(int16_t)r1) n_wrapped++;
      sum_1+=v0*scales[2*j+0]; sum_2+=v1*scales[2*j+1]; q4+=32; q8+=64; }
    sumf+=d*(sum_1+sum_2);
  }
  return sumf;
}
static double randn(void){ double u=(rand()+1.0)/(RAND_MAX+2.0), v=(rand()+1.0)/(RAND_MAX+2.0); return sqrt(-2*log(u))*cos(2*M_PI*v); }
int main(void){
  enum{N=4096}; static float w[N],a[N]; static block_q4_K bx[N/QK_K]; static block_q8_K by[N/QK_K];
  // 1. canonical witness: all weights 1.0, all activations 1.0
  for(int i=0;i<N;i++){ w[i]=1.0f; a[i]=1.0f; }
  quantize_q4_K(w,bx,N); quantize_q8_K(a,by,N);
  double fp=0; for(int i=0;i<N;i++) fp+=(double)w[i]*a[i];
  float r0=dot_q4K(N,bx,by,0); n_wrapped=0; float r1=dot_q4K(N,bx,by,1); long nw=n_wrapped; float r2=dot_q4K(N,bx,by,2);
  printf("witness 1 (w=1, a=1, n=%d): float %.1f exact-int %.3f rvv-vl256 %.3f fixed %.3f wrapped-subblocks %ld/%d\n", N, fp, r0, r1, r2, nw, N/32);
  printf("  first block: q4[0]=%d q8[0]=%d sc=%d\n", bx[0].qs[0]&15, by[0].qs[0], bx[0].scales[0]&63);
  // 2. sweep: Gaussian weights N(mw,1), activations N(ma,1); fraction of 32-subblocks that wrap
  printf("\nsweep (4096-dim dot products, 200 rows each; weights N(mw,1), activations N(ma,1))\n");
  printf("   mw     ma  wrapped/subblocks  max|err|/sum|w_i a_i|  max|err|/rms(exact)\n");
  double mws[]={0,0.5,1,2,4}, mas[]={0,1,2,4,8,1e3};
  srand(1);
  for(int iw=0;iw<5;iw++) for(int ia=0;ia<6;ia++){
    long tot=0, wr=0; double maxrel=0, maxerr=0, sse=0;
    for(int r=0;r<200;r++){
      for(int i=0;i<N;i++){ w[i]=mws[iw]+randn(); a[i]=mas[ia]+randn(); }
      quantize_q4_K(w,bx,N); quantize_q8_K(a,by,N);
      float e=dot_q4K(N,bx,by,0); n_wrapped=0; float g=dot_q4K(N,bx,by,1);
      wr+=n_wrapped; tot+=N/32;
      double l1=0; for(int i=0;i<N;i++) l1+=fabs((double)w[i]*a[i]);
      double rel=fabs(g-e)/l1; if(rel>maxrel)maxrel=rel; if(fabs(g-e)>maxerr)maxerr=fabs(g-e); sse+=(double)e*e; }
    printf("%5.1f %6.0f  %8ld/%ld   %.3g   %.3g\n", mws[iw], mas[ia], wr, tot, maxrel, maxerr/sqrt(sse/200));
  }
  return 0;
}
