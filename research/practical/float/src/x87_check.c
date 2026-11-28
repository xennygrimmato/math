// Compares the x87-compiled replica (x87_replica.c, built with -mfpmath=387) with the long-double model of f16.c.
#include "common.h"
uint16_t cvt(float f);
static uint16_t model(float f, int fast) {
    long double base_x = (fabsl((long double)f) * 0x1.0p+112L) * 0x1.0p-110L;
    const uint32_t w = u_of(f), shl1_w = w + w, sign = w & 0x80000000u;
    uint32_t bias = shl1_w & 0xFF000000u; if (bias < 0x71000000u) bias = 0x71000000u;
    uint32_t bits;
    if (!fast) { volatile float base = (float)base_x; volatile float sum = (float)((long double)f_of((bias >> 1) + 0x07800000u) + (long double)base); bits = u_of(sum); }
    else { long double s = (long double)f_of((bias >> 1) + 0x07800000u) + base_x; volatile float sum = (float)s; bits = u_of(sum); }
    return (uint16_t)((sign >> 16) | (shl1_w > 0xFF000000u ? 0x7E00u : ((bits >> 13) & 0x7C00u) + (bits & 0xFFFu)));
}
int main(){ long d0=0,d1=0;
#pragma omp parallel for reduction(+:d0,d1) schedule(dynamic,1)
 for(int64_t b=0;b<4096;b++) for(uint32_t k=0;k<(1u<<20);k++){ uint32_t u=(uint32_t)(b<<20)|k; float f=f_of(u); uint16_t c=cvt(f); if(c!=model(f,0)) d0++; if(c!=model(f,1)) d1++; }
 printf("gcc -mfpmath=387 compiled replica vs x87 model: std %ld, fast %ld mismatches over all 2^32\n",d0,d1); }
