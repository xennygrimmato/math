// Cross-library requantisation compatibility matrix (int32 accumulator -> int8), our own
// transcriptions of: TFLite/LiteRT MultiplyByQuantizedMultiplier (double rounding = gemmlowp
// SRDHM + RoundingDivideByPOT; TFLITE_SINGLE_ROUNDING), TFLite QuantizeMultiplier, TFLite
// int64-input path (16-bit reduced multiplier), XNNPACK xnn_qs8_requantize_rndnu and
// xnn_qs8_requantize_fp32 (float scale, lrintf), XNNPACK rndnu NEON microkernel sequence
// (vqshl, vqdmulh, vrshl, vqmovn: scalar emulation of the Arm semantics).
// The same real scale s (double) is given to every library: TFLite derives (M, shift) from s
// in double; XNNPACK receives (float)s, as the TFLite XNNPACK delegate passes float scales.
// gcc -O2 -o rq requant_matrix.c -lm
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static int32_t w32(int64_t v){ return (int32_t)(uint32_t)(uint64_t)v; }
static int32_t srdhm(int32_t a,int32_t b){ if(a==b&&a==INT32_MIN) return INT32_MAX; int64_t ab=(int64_t)a*b; int64_t nudge=ab>=0?(1<<30):(1-(1<<30)); return (int32_t)((ab+nudge)/(1ll<<31)); }
static int32_t rdbpot(int32_t x,int e){ int32_t mask=(int32_t)((1ll<<e)-1), rem=x&mask, thr=(mask>>1)+(x<0?1:0); return (x>>e)+(rem>thr?1:0); }
static int32_t tfl_dr(int32_t x,int32_t M,int sh){ int ls=sh>0?sh:0, rs=sh>0?0:-sh; return rdbpot(srdhm(w32((int64_t)x*(1ll<<ls)),M),rs); }
static int64_t tfl_sr64(int32_t x,int32_t M,int sh){ int ts=31-sh; return ((int64_t)x*M+(1ll<<(ts-1)))>>ts; }
static int32_t tfl_i64(int64_t x,int32_t M,int sh){ int32_t red=(M<0x7FFF0000)?((M+(1<<15))>>16):0x7FFF; int ts=15-sh; return (int32_t)((x*red+(1ll<<(ts-1)))>>ts); }
static void quantize_multiplier(double s,int32_t*M,int*sh){ if(s==0){*M=0;*sh=0;return;} double q=frexp(s,sh); int64_t qf=(int64_t)round(q*(1ll<<31)); if(qf==(1ll<<31)){qf/=2;++*sh;} if(*sh<-31){*sh=0;qf=0;} *M=(int32_t)qf; }
static int32_t xnn_rndnu(int32_t x,float scale){ uint32_t b; memcpy(&b,&scale,4); int32_t m=(b&0x7FFFFF)|0x800000; uint32_t shift=127+23-(b>>23); int64_t r=1ll<<(shift-1); return w32(((int64_t)x*m+r)>>shift); }
static int32_t xnn_fp32_unclamped(int32_t x,float scale, float lo, float hi){ float v=(float)x*scale; v=v<lo?lo:v; v=v>hi?hi:v; return (int32_t)lrintf(v); }
// NEON rndnu microkernel: vqshlq_s32(acc, pre) ; vqdmulhq_s32(acc, M) ; vrshlq_s32(acc, -post) ; then saturating narrow
static int32_t sat32(int64_t v){ return v>INT32_MAX?INT32_MAX:(v<INT32_MIN?INT32_MIN:(int32_t)v); }
static int32_t xnn_rndnu_neon(int32_t x,float scale){ uint32_t b; memcpy(&b,&scale,4);
  int32_t M=(int32_t)(((b&0x7FFFFF)|0x800000)<<7); int32_t shift=127+31-32-(int32_t)(b>>23); int32_t post=shift>1?shift:1; int32_t pre=shift-post; // pre<=0: left shift by -pre
  int64_t v=x; if(pre<0) v=sat32(v*(1ll<<(-pre))); else v=v>>pre;
  int32_t a=(int32_t)v; int32_t hm=(a==INT32_MIN&&M==INT32_MIN)?INT32_MAX:(int32_t)(((int64_t)a*M*2)>>32);  // vqdmulh: (2ab)>>32, saturating
  int64_t r=((int64_t)hm+(1ll<<(post-1)))>>post; return sat32(r); }
static int c8(int64_t v,int zp){ v+=zp; return v<-128?-128:(v>127?127:(int)v); }
static int c8clampfirst(int32_t v,int zp){ int lo=-128-zp, hi=127-zp; int r=v<lo?lo:(v>hi?hi:v); return r+zp; }
#define NV 7
static const char*names[NV]={"TFL-DR(=gemmlowp=CMSIS-NN default)","TFL-SR(=CMSIS-NN single)","TFL-int64 path (16-bit M)","XNN rndnu scalar","XNN rndnu NEON","XNN fp32 (lrintf)","exact round-half-away"};
static uint64_t rng=88172645463325252ull; static uint64_t xr(void){ rng^=rng<<13; rng^=rng>>7; rng^=rng<<17; return rng; }
static void eval(int32_t x,double s,int zp,int out[NV]){
  int32_t M; int sh; quantize_multiplier(s,&M,&sh); float sf=(float)s;
  out[0]=c8(tfl_dr(x,M,sh),zp);
  int64_t sr=tfl_sr64(x,M,sh); out[1]=c8(sr>INT32_MAX?INT32_MAX:(sr<INT32_MIN?INT32_MIN:sr),zp);
  out[2]=(sh<8)?c8(tfl_i64(x,M,sh),zp):-999;
  out[3]=c8clampfirst(xnn_rndnu(x,sf),zp);
  out[4]=c8(xnn_rndnu_neon(x,sf),zp);
  out[5]=xnn_fp32_unclamped(x,sf,(float)(-128-zp),(float)(127-zp))+zp;
  long double e=(long double)x*s; long double r=e>=0?floorl(e+0.5L):-floorl(-e+0.5L); out[6]=c8(r>4e18?(int64_t)4e18:(r<-4e18?(int64_t)-4e18:(int64_t)r),zp);
}
static void run(const char*title,double smin,double smax,int32_t xmax,int ties,long N){
  long diff[NV][NV]; int maxd[NV][NV]; memset(diff,0,sizeof diff); memset(maxd,0,sizeof maxd);
  int32_t wit[NV][NV]; double wits[NV][NV]; int witz[NV][NV];
  for(long it=0;it<N;it++){
    double s=exp(log(smin)+(log(smax)-log(smin))*((xr()>>11)*(1.0/9007199254740992.0)));
    int zp=(int)(xr()%256)-128; int32_t x;
    if(ties){ // x near a half-integer of x*s inside the unclamped range
      double t=((int64_t)(xr()%256)-128)+0.5; int64_t xi=llround(t/s)+((int64_t)(xr()%5)-2); if(xi>xmax)xi=xmax; if(xi<-xmax)xi=-xmax; x=(int32_t)xi; }
    else if(ties==2){ double t=((xr()>>11)*(1.0/9007199254740992.0))*400.0-200.0; int64_t xi=llround(t/s); if(xi>xmax)xi=xmax; if(xi<-xmax)xi=-xmax; x=(int32_t)xi; }
    else x=(int32_t)((int64_t)(xr()%(2ull*xmax+1))-xmax);
    int o[NV]; eval(x,s,zp,o);
    for(int i=0;i<NV;i++) for(int j=i+1;j<NV;j++){ if(o[i]==-999||o[j]==-999) continue; int d=abs(o[i]-o[j]); if(d){diff[i][j]++; if(d>maxd[i][j]){maxd[i][j]=d; wit[i][j]=x; wits[i][j]=s; witz[i][j]=zp;}} }
  }
  printf("\n== %s: scale in [%g,%g), |x|<=%d, %s, %ld samples\n", title, smin, smax, xmax, ties==1?"x chosen near rounding ties":(ties==2?"x*s uniform in [-200,200]":"x uniform"), N);
  for(int i=0;i<NV;i++) for(int j=i+1;j<NV;j++) if(diff[i][j]) printf("  %-36s vs %-30s differ %8.4f%%  max|d|=%3d  e.g. x=%d s=%.17g zp=%d\n", names[i], names[j], 100.0*diff[i][j]/N, maxd[i][j], wit[i][j], wits[i][j], witz[i][j]);
}
int main(void){
  run("GEMM-like",1e-6,1.0,1<<24,1,4000000);
  run("GEMM-like",1e-6,1.0,1<<30,2,4000000);
  run("GEMM-like",1e-6,1.0,INT32_MAX,0,4000000);
  run("scale >= 1 (left shifts, e.g. ADD/rescale ops)",1.0,256.0,INT32_MAX,0,4000000);
  run("scale >= 1, near ties",1.0,256.0,1<<20,1,4000000);
  return 0;
}
