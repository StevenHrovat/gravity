import numpy as np
from flux import build
def secgaps(K,Fperm):
    N=K.shape[0]; out={}
    I=np.eye(N)
    for name,sgn in (("even",1),("odd",-1)):
        P=(I+sgn*I[:,Fperm].T)/2
        ev=np.linalg.eigvalsh(P@K@P); ev=np.sort(ev[ev>1e-12*ev.max()])[::-1]; out[name]=ev
    return out
mx,ms=4,8
gx,Jx=0.25,0.1               # centre-odd layer: same toy as before
K1,idx1,N1=build(mx,gx,Jx)
for (gs,Js,label) in ((0.5,0.25,"layer2 ordered (Kt=1.0,Ks=0.5)"),(0.1,0.05,"layer2 disordered (Kt=0.2,Ks=0.1)")):
    K2,idx2,N2=build(ms,gs,Js)
    s1=1-2*((idx1[:,None]>>np.arange(mx))&1); e1=np.sum(s1*np.roll(s1,-1,axis=1),axis=1)/mx
    s2=1-2*((idx2[:,None]>>np.arange(ms))&1); e2=np.sum(s2*np.roll(s2,-1,axis=1),axis=1)/ms
    print(label)
    for eps in (0.0,0.05,0.2,0.6):
        # K((x,s),(y,t)) = K1(x,y) K2(s,t) exp(eps*(e1(x)e2(s)+e1(y)e2(t))/2 ... symmetric coupling)
        C1=e1[:,None]*e2[None,:]                       # coupling energy on a slice, shape (N1,N2)
        c=np.exp(eps*C1.reshape(-1))                   # per-slice weight
        K=np.kron(K1,K2)*np.sqrt(c)[:,None]*np.sqrt(c)[None,:]
        # F acts on x only: index (a,b) -> (a^full, b) ; kron index = a*N2+b
        a=np.arange(N1*N2)//N2; b=np.arange(N1*N2)%N2
        Fp=((a^(N1-1))*N2+b)
        sg=secgaps(K,Fp)
        lam0=sg["even"][0]
        g_odd=-np.log(sg["odd"][0]/lam0); g_even=-np.log(sg["even"][1]/lam0)
        print(f"   eps={eps:4.2f}: g_odd(flux)={g_odd:.4f}  g_even(singlet)={g_even:.5f}")
