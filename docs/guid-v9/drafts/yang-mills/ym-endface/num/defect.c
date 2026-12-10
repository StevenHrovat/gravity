// Numerical toy: Ising with a bond-flip defect on a face patch S at one time cut.
// Z_S/Z = prod_k <exp(-2 Kt s s')>_{S_k} (chain of ratios, adding one flipped temporal bond at a time).
// usage: defect D L Lt Ks Kt smax therm nsweep nblocks seed
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t st[2];
static inline uint64_t rotl(const uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(void){uint64_t s0=st[0],s1=st[1],r=s0+s1;s1^=s0;st[0]=rotl(s0,55)^s1^(s1<<14);st[1]=rotl(s1,36);return r;}
static inline double rnd(void){return (nxt()>>11)*(1.0/9007199254740992.0);}
int D,L,Lt,V; double Ks,Kt;
signed char *s; signed char *flip; // flip[site] for temporal bond (x,y,0)-(x,y,1)
static inline int idx(int x,int y,int t){return (D==1)? (x*Lt+t) : ((x*L+y)*Lt+t);}
int main(int argc,char**argv){
  D=atoi(argv[1]);L=atoi(argv[2]);Lt=atoi(argv[3]);Ks=atof(argv[4]);Kt=atof(argv[5]);
  int smax=atoi(argv[6]);int therm=atoi(argv[7]);int nsw=atoi(argv[8]);int nb=atoi(argv[9]);
  st[0]=atoll(argv[10])*0x9E3779B97F4A7C15ULL+1;st[1]=0xD1B54A32D192ED03ULL^st[0];for(int i=0;i<20;i++)nxt();
  int Ly=(D==1)?1:L; V=L*Ly*Lt;
  s=malloc(V);flip=calloc(V,1);for(int i=0;i<V;i++)s[i]=(rnd()<0.5)?1:-1;
  // site order for defect growth
  int nsite=(D==1)?smax:smax*smax; int *ox=malloc(nsite*sizeof(int)),*oy=malloc(nsite*sizeof(int));
  int c=0;
  if(D==1){for(int i=0;i<smax;i++){ox[c]=i;oy[c]=0;c++;}}
  else{for(int k=0;k<smax;k++){ for(int i=0;i<k;i++){ox[c]=k;oy[c]=i;c++;} for(int i=0;i<k;i++){ox[c]=i;oy[c]=k;c++;} ox[c]=k;oy[c]=k;c++; }}
  double pk[4096];// exp table for local field not used; compute directly
  double logc=0,var=0;
  printf("# D=%d L=%d Lt=%d Ks=%g Kt=%g\n# patch_sites logc err  (cumulative; rows at completed s x s patches or every site for D=1)\n",D,L,Lt,Ks,Kt);
  for(int k=0;k<nsite;k++){
    int bx=ox[k],by=oy[k];
    int b0=idx(bx,by,0),b1=idx(bx,by,1);
    double rb[64];int nbk=nb; if(nbk>64)nbk=64;
    for(int sw=0;sw<therm;sw++){
      for(int i=0;i<V;i++){ int p=(int)(nxt()%V); int t=p%Lt; int r=p/Lt; int x,y; if(D==1){x=r;y=0;}else{x=r/L;y=r%L;}
        double h=0;
        h+=Ks*(s[idx((x+1)%L,y,t)]+s[idx((x+L-1)%L,y,t)]);
        if(D==2)h+=Ks*(s[idx(x,(y+1)%L,t)]+s[idx(x,(y+L-1)%L,t)]);
        int tu=(t+1)%Lt,td=(t+Lt-1)%Lt;
        double su=(t==0&&flip[idx(x,y,0)])?-1:1; // bond t->t+1 at t==0
        double sd=(td==0&&flip[idx(x,y,0)])?-1:1; // bond td->t at td==0
        h+=Kt*(su*s[idx(x,y,tu)]+sd*s[idx(x,y,td)]);
        double dE=2*s[p]*h; if(dE<=0||rnd()<exp(-dE))s[p]=-s[p]; }
    }
    int per=nsw/nbk;
    double lsum=0,lsq=0,rmean=0;
    for(int b=0;b<nbk;b++){
      double acc=0;
      for(int sw=0;sw<per;sw++){
        for(int i=0;i<V;i++){ int p=(int)(nxt()%V); int t=p%Lt; int r=p/Lt; int x,y; if(D==1){x=r;y=0;}else{x=r/L;y=r%L;}
          double h=0;
          h+=Ks*(s[idx((x+1)%L,y,t)]+s[idx((x+L-1)%L,y,t)]);
          if(D==2)h+=Ks*(s[idx(x,(y+1)%L,t)]+s[idx(x,(y+L-1)%L,t)]);
          int tu=(t+1)%Lt,td=(t+Lt-1)%Lt;
          double su=(t==0&&flip[idx(x,y,0)])?-1:1;
          double sd=(td==0&&flip[idx(x,y,0)])?-1:1;
          h+=Kt*(su*s[idx(x,y,tu)]+sd*s[idx(x,y,td)]);
          double dE=2*s[p]*h; if(dE<=0||rnd()<exp(-dE))s[p]=-s[p]; }
        acc+=exp(-2*Kt*s[b0]*s[b1]);
      }
      rb[b]=acc/per; rmean+=rb[b];
    }
    rmean/=nbk; double v=0; for(int b=0;b<nbk;b++)v+=(rb[b]-rmean)*(rb[b]-rmean); v/=(nbk*(nbk-1.0));
    logc+=log(rmean); var+=v/(rmean*rmean);
    flip[idx(bx,by,0)]=1;
    int done=0;
    if(D==1)done=1; else { int ss=(int)(sqrt((double)(k+1))+0.5); if(ss*ss==k+1)done=1; }
    if(done)printf("%d %.5f %.5f\n",k+1,logc,sqrt(var));
    fflush(stdout);
  }
  return 0;}
