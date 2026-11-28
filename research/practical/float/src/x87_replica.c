// Our replica of ggml_compute_fp32_to_fp16 (ggml-impl.h:438-462), compiled separately with -mfpmath=387
// (FLT_EVAL_METHOD == 2) and compared by x87_check.c with the long-double model used in f16.c.
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static float fb(uint32_t w){float f; memcpy(&f,&w,4); return f;}
static uint32_t bf(float f){uint32_t w; memcpy(&w,&f,4); return w;}
/* our replica of the portable algorithm, compiled for i386 with x87 math */
__attribute__((noinline)) uint16_t cvt(float f){
  const float scale_to_inf = 0x1.0p+112f, scale_to_zero = 0x1.0p-110f;
  float base = (fabsf(f) * scale_to_inf) * scale_to_zero;
  const uint32_t w = bf(f), shl1_w = w + w, sign = w & 0x80000000u;
  uint32_t bias = shl1_w & 0xFF000000u; if (bias < 0x71000000u) bias = 0x71000000u;
  base = fb((bias >> 1) + 0x07800000u) + base;
  const uint32_t bits = bf(base);
  const uint32_t nonsign = ((bits >> 13) & 0x7C00u) + (bits & 0xFFFu);
  return (uint16_t)((sign >> 16) | (shl1_w > 0xFF000000u ? 0x7E00u : nonsign));
}

