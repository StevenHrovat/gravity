# 2D SU(2) Yang-Mills, heat-kernel action, torus/annulus (exact, cutoff independent). Float scan (NOT certified).
import math
def sums(t, M=200):
    SA=sum((-1)**(n-1)*math.exp(-t*n*n) for n in range(1,M)); SB=sum(math.exp(-t*n*n) for n in range(1,M))
    return SA,SB
def r_torus(t):
    a,b=sums(t); return a/b
def chi(n,phi):
    return n*(1 if phi==0 else 0) if math.sin(phi)==0 and phi==0 else (math.sin(n*phi)/math.sin(phi) if abs(math.sin(phi))>1e-12 else n*((-1)**(n-1) if phi>1 else 1))
def annulus(t,phi,psi,twist,M=80):
    s=0.0
    for n in range(1,M):
        s+= chi(n,phi)*chi(n,psi)*((-1)**(n-1) if twist else 1)*math.exp(-t*(n*n-1))
    return s
target=math.sqrt(2)-1
for t in [0.1,0.2,0.3,0.5,0.8,1.0,1.2,1.5,2,3]:
    r=r_torus(t)
    # pointwise min over class angles
    G=60; mn=1e9; arg=None
    for i in range(G+1):
        for j in range(G+1):
            phi=math.pi*i/G; psi=math.pi*j/G
            z=annulus(t,phi,psi,False); zt=annulus(t,phi,psi,True)
            if z>0 and zt/z<mn: mn=zt/z; arg=(i,j)
    print(f"t={t:4} torus r={r:.6f} theta={math.degrees(math.atan(r)):7.3f}deg  annulus pointwise min ratio={mn:.6f} at {arg}  (sqrt2-1={target:.6f})")
