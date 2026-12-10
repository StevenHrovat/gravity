import numpy as np
from flux import build
mx,ms=3,4
K1,i1,N1=build(mx,0.25,0.1); K2,i2,N2=build(ms,0.5,0.25)
s1=1-2*((i1[:,None]>>np.arange(mx))&1); e1=np.sum(s1*np.roll(s1,-1,axis=1),axis=1)/mx
s2=1-2*((i2[:,None]>>np.arange(ms))&1); e2=np.sum(s2*np.roll(s2,-1,axis=1),axis=1)/ms
for eps in (0,0.2,0.6):
    c=np.exp(eps*(e1[:,None]*e2[None,:]).reshape(-1))
    K=np.kron(K1,K2)*np.sqrt(c)[:,None]*np.sqrt(c)[None,:]
    ev=np.linalg.eigvalsh(K); print(f"eps={eps}: min eig K/max = {ev.min()/ev.max():.3e}  (K1 min {np.linalg.eigvalsh(K1).min()/np.linalg.eigvalsh(K1).max():.2e}, K2 min {np.linalg.eigvalsh(K2).min()/np.linalg.eigvalsh(K2).max():.2e})")
