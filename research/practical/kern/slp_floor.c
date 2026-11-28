// How fast can a straight-line program of A scalar additions run, if A is at the counting lower
// bound for a generic ternary n x n matrix?  Counting bound: a program of A two-operand signed
// additions over n inputs has at most (2(n+A))^(2A) shapes, and there are 3^(n*n) matrices, so
// A >= n*n*log2(3) / (2*log2(2(n+A))).  For n = 4096 this gives A >= ~0.66 million.
// We time a random DAG with exactly that many additions (operands uniform over earlier nodes):
// this is NOT a matvec for a real matrix, only an optimistic floor for the execution cost of any
// "shared-subexpression" scheme on unstructured weights (it ignores the cost of emitting outputs).
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static uint64_t rs=88172645463325252ULL;static inline uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(void){
  int n=4096;double A=n*(double)n/20;for(int it=0;it<50;it++)A=n*(double)n*log2(3.0)/(2*log2(2*(n+A)));
  int a=(int)A;printf("n=%d counting lower bound A >= %d additions (n^2/%.1f)\n",n,a,n*(double)n/a);
  int32_t*v=malloc(sizeof(int32_t)*(n+a));uint32_t*op=malloc(sizeof(uint32_t)*2*a);
  for(int i=0;i<n;i++)v[i]=(int)(rnd()%255)-127;
  for(int i=0;i<a;i++){op[2*i]=rnd()%(n+i);op[2*i+1]=rnd()%(n+i);}
  double best=1e9;int32_t chk=0;
  for(int rep=0;rep<15;rep++){double t0=now();for(int i=0;i<a;i++)v[n+i]=v[op[2*i]]-v[op[2*i+1]];double t=now()-t0;if(t<best)best=t;chk^=v[n+a-1];}
  printf("random-operand SLP with %d additions: %.3f ms  (%.2f ns per addition)  [chk %d]\n",a,best*1e3,best*1e9/a,chk);
  // locality-friendly variant: operands within a window of 4096 earlier nodes (as a blocked table scheme would have)
  for(int i=0;i<a;i++){int lo=n+i>4096?n+i-4096:0;op[2*i]=lo+rnd()%(n+i-lo);op[2*i+1]=lo+rnd()%(n+i-lo);}
  best=1e9;for(int rep=0;rep<15;rep++){double t0=now();for(int i=0;i<a;i++)v[n+i]=v[op[2*i]]-v[op[2*i+1]];double t=now()-t0;if(t<best)best=t;chk^=v[n+a-1];}
  printf("windowed-operand SLP (window 4096)      : %.3f ms  (%.2f ns per addition)  [chk %d]\n",best*1e3,best*1e9/a,chk);
  return 0;
}
