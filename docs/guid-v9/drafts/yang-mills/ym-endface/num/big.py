import numpy as np, sys, itertools, time
Ks,Kt=0.2,0.5   # = 2J, 2gamma  (J=0.1, gamma=0.25)
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def sample_rows(m,Lt,nconf,therm=300,gap=25):
    s=rng.choice([-1,1],size=(m,Lt)).astype(np.int8)
    ii,tt=np.meshgrid(np.arange(m),np.arange(Lt),indexing='ij'); par=((ii+tt)%2)
    def sweep():
        for p in (0,1):
            h=Ks*(np.roll(s,1,0)+np.roll(s,-1,0))+Kt*(np.roll(s,1,1)+np.roll(s,-1,1))
            up=rng.random(s.shape)<1/(1+np.exp(-2*h))
            new=np.where(up,1,-1).astype(np.int8)
            s[par==p]=new[par==p]
    for _ in range(therm): sweep()
    out=[]
    for c in range(nconf):
        for _ in range(gap): sweep()
        out.append(s.copy())
    return out
def logW(x,y,n):
    """log of interior sum W(x,y) for batch x,y:(P,m) in +-1; n>=1 time steps (n-1 interior rows)."""
    P,m=x.shape
    if n==1: return Kt*np.sum(x*y,axis=1)
    d=1<<(n-1)
    A=np.array(list(itertools.product([1,-1],repeat=n-1)))   # (d,n-1)
    S=np.exp(Ks*(A@A.T))                                      # spatial coupling between neighbouring columns
    chain=np.sum(A[:,:-1]*A[:,1:],axis=1) if n>2 else np.zeros(d)
    D={}
    for xs in (1,-1):
        for ys in (1,-1):
            D[(xs,ys)]=np.exp(Kt*(xs*A[:,0]+chain+ys*A[:,-1]))
    tab=np.stack([D[(1,1)],D[(1,-1)],D[(-1,1)],D[(-1,-1)]])    # index (x<0)*2+(y<0)
    ci=((x<0).astype(int)*2+(y<0).astype(int))                  # (P,m)
    prod=np.broadcast_to(np.eye(d),(P,d,d)).copy(); lg=np.zeros(P)
    for l in range(m):
        Ml=tab[ci[:,l]][:,:,None]*S[None,:,:]
        prod=np.matmul(prod,Ml)
        mx=prod.max(axis=(1,2)); prod/=mx[:,None,None]; lg+=np.log(mx)
    tr=np.trace(prod,axis1=1,axis2=2)
    return lg+np.log(tr)
def delta(x,y,n): return logW(x,y,n)-logW(x,-y,n)
def stats(D):
    a=np.abs(D); r=np.tanh(a/2)
    return dict(mean_r=r.mean(),med_r=np.median(r),P3=(r>0.3).mean(),P1=(r>0.1).mean(),Dstd_over_sqrtm=None,absD=a.mean())
if __name__=="__main__":
    mode=sys.argv[2]
    if mode=="validate":
        sys.path.insert(0,'.')
        from flux import build
        m=8;n=4
        K,idx,N=build(m,0.25,0.1); Kn=np.linalg.matrix_power(K,n); Fall=idx^(N-1)
        rows=sample_rows(m,24,20)
        xs=np.array([r[:,0] for r in rows]);ys=np.array([r[:,5] for r in rows])
        def toidx(v): return ((v<0).astype(int)<<np.arange(m)).sum(axis=1)
        ix,iy=toidx(xs),toidx(ys)
        r_ex=np.abs(Kn[ix,iy]-Kn[ix,Fall[iy]])/(Kn[ix,iy]+Kn[ix,Fall[iy]])
        r_w=np.tanh(np.abs(delta(xs.astype(float),ys.astype(float),n))/2)
        print("max |r_exact - r_transfer| =",np.max(np.abs(r_ex-r_w)))
        fr=np.ones((1,m))
        print("frozen:",np.tanh(abs(delta(fr,fr,n))/2)[0],"exact:",np.abs(Kn[0,0]-Kn[0,N-1])/(Kn[0,0]+Kn[0,N-1]))
    else:
        ms=[int(a) for a in sys.argv[3].split(',')]; ns=[int(a) for a in sys.argv[4].split(',')]
        Lt=48; nconf=int(sys.argv[5]) if len(sys.argv)>5 else 60
        for m in ms:
            t0=time.time()
            confs=sample_rows(m,Lt,nconf)
            for n in ns:
                # M1: rows (t,t+n) same config ; M2: rows from different configs
                X1=np.array([c[:,t] for c in confs for t in (0,16,32)],float); Y1=np.array([c[:,(t+n)%Lt] for c in confs for t in (0,16,32)],float)
                R=np.array([c[:,0] for c in confs],float); perm=np.roll(np.arange(len(R)),7)
                X2=R; Y2=R[perm]
                D1=delta(X1,Y1,n); D2=delta(X2,Y2,n)
                fr=np.ones((1,m)); Df=delta(fr,fr,n)[0]
                for nm,D in (("M1",D1),("M2",D2)):
                    r=np.tanh(np.abs(D)/2)
                    print(f"m={m:4d} n={n}: {nm} N={len(D)} mean r={r.mean():.4f} med r={np.median(r):.4f} P(r>.1)={np.mean(r>.1):.3f} P(r>.3)={np.mean(r>.3):.3f} <|D|>/sqrt(m)={np.abs(D).mean()/np.sqrt(m):.4f} <D>/m={D.mean()/m:+.4f} sd(D)/sqrt(m)={D.std()/np.sqrt(m):.4f}",flush=True)
                print(f"m={m:4d} n={n}: frozen Delta={Df:.3f} r_frozen={np.tanh(Df/2):.4f}  Delta_frozen/m={Df/m:.4f}",flush=True)
            print(f"  (m={m} done in {time.time()-t0:.0f}s)",flush=True)
