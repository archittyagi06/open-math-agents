"""Search clean odd-exponent seed obstructions; output reconstructible witnesses."""
from array import array
from functools import cache
import sys

MAX_Q = int(sys.argv[1])
MAX_R = int(sys.argv[2])
least = array("I", range(MAX_Q+2))
for p in range(2,int((MAX_Q+1)**.5)+1):
    if least[p]==p:
        for u in range(p*p,MAX_Q+2,p):
            if least[u]==u:least[u]=p

@cache
def factors(n):
    out=[]
    while n>1:
        p=least[n]
        e=0
        while n%p==0:
            n//=p
            e+=1
        out.append((p,e))
    return tuple(out)

def chain(q,seen):
    seen[q] = 0
    queue=[q]
    while queue:
        p=queue.pop()
        if p%3==2:
            return ("another-three",p)
        for c,v in factors(p+1):
            if c in (2,5):
                continue
            if v!=1:
                return ("simple-square",p,c)
            if c in (3,7,13) and (p,c) not in ((13,7),(103,13)):
                return ("reserved-source",p,c)
            if c in seen:
                return ("two-sources",p,c,seen[c])
            seen[c]=p
            queue.append(c)
    return None

all_r=blocked=0
survive=[]
for r in range(43,MAX_R+1,6):
    if least[r]!=r:continue
    all_r+=1
    seen={}
    qs=[]
    for q in range(2*r+1,MAX_Q+1,2*r):
        if least[q]!=q or pow(5,r,q)!=q-1:continue
        if q in seen:
            print(r,q,("seed-and-shift",seen[q]),flush=True)
            blocked+=1
            break
        qs.append(q)
        fault=chain(q,seen)
        if fault:
            print(r,q,fault,'seed factors',qs,flush=True)
            blocked+=1
            break
    else:
        survive.append((r,len(qs)))
print('blocked',blocked,'of',all_r,'remaining',survive,flush=True)
