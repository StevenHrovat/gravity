"""Table E: high-T branch step map near and above theta* (several K, collapse onto one curve)."""
import numpy as np
from twist_test import ratio, deg, Kc
ths = deg(2**0.25/(2+2**0.25))
pts=[]
for t in [-0.0005,-0.001,-0.002]:
    K=Kc*(1+t)
    for L in [16,32,48,64,96,128,192,256,384,512,768,1024]:
        a,b=deg(ratio(L,K)),deg(ratio(2*L,K))
        if a<=22.5: pts.append((a,b,t,L))
pts.sort()
print("Table E: high-T branch step map near and above the fixed point theta* = %.3f deg" % ths)
print(" theta(L)  theta(2L)  step   (theta(2L)-th*)/(theta(L)-th*)   t, L")
for a,b,t,L in pts:
    print(f" {a:8.4f} {b:9.4f} {b-a:6.4f}   {(b-ths)/(a-ths):6.3f}                         {t}, {L}")
for lo in [20.5,20.7,21.0,21.5,22.0]:
    s=[b-a for a,b,_,_ in pts if a>=lo]
    print(f"theta in [{lo},22.5]: min step {min(s):.4f} deg ({len(s)} pts)")
