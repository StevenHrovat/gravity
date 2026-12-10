import numpy as np, sys
sys.argv=[sys.argv[0],'1','x']+sys.argv[1:]
import big
from big import delta
rng=np.random.default_rng(5)
def sa(m,n,S,P=48,steps=4000,T0=0.6,T1=0.01):
    # start: random x, y with |ov|<=S
    x=rng.choice([-1.,1.],size=(P,m)); y=x.copy()
    # make overlap ~0: flip half of y
    idx=np.argsort(rng.random((P,m)),axis=1)[:,:m//2]
    for p in range(P): y[p,idx[p]]*=-1
    ov=lambda x,y:(x*y).sum(1)
    D=delta(x,y,n); best=np.abs(D).copy(); bx=x.copy(); by=y.copy()
    for t in range(steps):
        T=T0*(T1/T0)**(t/steps)
        x2=x.copy();y2=y.copy()
        l=rng.integers(0,m,size=P); which=rng.random(P)<0.5
        for p in range(P):
            if which[p]: x2[p,l[p]]*=-1
            else: y2[p,l[p]]*=-1
        ok=np.abs(ov(x2,y2))<=S
        D2=delta(x2,y2,n)
        acc=ok&((np.abs(D2)>=np.abs(D))|(rng.random(P)<np.exp((np.abs(D2)-np.abs(D))/T)))
        x[acc]=x2[acc];y[acc]=y2[acc];D[acc]=D2[acc]
        imp=np.abs(D)>best; best[imp]=np.abs(D)[imp]
    return np.tanh(best.max()/2),best.max()
if __name__=="__main__":
    n=int(sys.argv[3]);S=int(sys.argv[4])
    for m in [int(a) for a in sys.argv[5].split(',')]:
        steps=int(sys.argv[6]) if len(sys.argv)>6 else 3000
        r,D=sa(m,n,S,steps=steps)
        print(f"SA n={n} S={S} m={m}: sup_R~{r:.4f} (Delta={D:.3f}, Delta/m={D/m:.4f})",flush=True)
