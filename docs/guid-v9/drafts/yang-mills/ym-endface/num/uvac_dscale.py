import numpy as np
from uvac import TwoLayer,gaps
Kc=0.5*np.log(1+np.sqrt(2))
print("# critical layer2 + field delta (unique vacuum, Z2' explicitly broken), eps=0.2: g_even vs delta, ms=10,12,14")
for d in (0.3,0.1,0.03,0.01):
    row=[]
    for ms in (10,12,14):
        go,ge=gaps(TwoLayer(3,0.25,0.1,ms,Kc/2,Kc/2,0.2,d)); row.append(f"ms={ms}: {ge:.4f}")
    print(f"delta={d}: g_odd={go:.4f} | "+"  ".join(row), flush=True)
