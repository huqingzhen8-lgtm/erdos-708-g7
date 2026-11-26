from math import gcd,isqrt,prod
from functools import lru_cache
G=(0,1,2,4,5,6,8,9)

@lru_cache(None)
def verify(m, p, cs):
    d=len(cs); t=G[7-d]; h=max(cs); r=prod(cs)
    l=1
    for z in range(1,h+1):
        if r%z==0:l=l*z//gcd(l,z)
    @lru_cache(None)
    def fresh(q,b):
        if q==1:return True
        if b==0:return False
        cap=m//(10-b)
        return any(q%f==0 and fresh(q//f,b-1) for f in range(min(q,cap),0,-1))
    size=[bin(j).count('1') for j in range(1<<h)]
    for y in range(l):
        rem=[r]*(1<<h);good=[]
        for s in range(1<<h):
            if s:
                bit=s&-s;u=rem[s-bit]
                rem[s]=u//gcd(u,gcd(l,y+bit.bit_length()))
            if size[s]+t<=9 and fresh(rem[s],9-size[s]-t):good.append(s)
        for o in range(1<<h):
            if size[o]<=t and not any(not s&o and size[s]+size[o]>=d for s in good):return False
    return True
def solve(A):
    m=max(A)
    for p in range(max(10,m//9)+1,m//3+1):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        group=tuple(sorted(a//p for a in A if a%p==0))
        if group and verify(m,p,group):return True
    return False
