"""Explore fixed-prefix choices in the remaining repeated-eleven cases."""
from array import array
from math import exp, log1p
import sys

LIMIT = int(sys.argv[1])
KNOWN_SOURCE = int(sys.argv[2])
STOP = int(sys.argv[3])
FIXED = {7, 43, 127, 241, 967, KNOWN_SOURCE}
if KNOWN_SOURCE == 307:
    FIXED.add(613)
FORBIDDEN = {3, 5, 13, 31, 61}
LOW = (305/256)/(1+2**-20)/(1+11**-6)
HIGH = 305/256

least = array("I", range(LIMIT+2))
for p in range(2, int((LIMIT+1)**0.5)+1):
    if least[p] == p:
        for t in range(p*p,LIMIT+2,p):
            if least[t] == t:
                least[t] = p

def factors(n):
    out = []
    for q in (2,11):
        while n%q == 0:
            n //= q
    while n > 1:
        q = least[n]
        n //= q
        if q in FORBIDDEN or q%3 != 1 or n%q == 0:
            return None
        out.append(q)
    return out

# Propagate mandatory shifts and one-incoming-source constraints, as in PR #42452.
incoming = {}
for p in FIXED:
    for q in factors(p+1):
        assert q in FIXED and q not in incoming
        incoming[q] = p
live = set()
cands = []
for p in range(7,LIMIT+1,6):
    if least[p] != p or p in FORBIDDEN:
        continue
    fs = factors(p+1)
    if fs is None or any(q not in live or incoming.get(q,p)!=p for q in fs):
        continue
    live.add(p)
    if p not in FIXED:
        cands.append((p,fs))
print('live', len(live), 'choices',len(cands),'fixed',sorted(FIXED),flush=True)
# Sparse prime-index IDs avoid shifting through the entire numeric range.
idx = {q:i for i,q in enumerate(sorted(live))}
cands = [(p,sum(1<<idx[q] for q in fs),1<<idx[p]) for p,fs in cands]
fixed = sum(1<<idx[p] for p in FIXED)
used = sum(1<<idx[p] for p in incoming)
prefix_product = 1.
for p in FIXED:
    prefix_product *= 1+1/p

def removable_tail(cutoff):
    # Each 11^j row has sum B(q)-1 <= 4/(m-2) where m is its first q+1.
    # The remaining rows begin at 2*11^j; their increments also sum geometrically.
    total = 0.
    base = 1
    while base < 2*cutoff:
        m = 2*base
        while m < cutoff+1:
            m *= 2
        total += 4/(m-2)
        base *= 11
    return total + (4/(2*base-2))*11/10

# The tail for an open descendant uses one path whose first prime is >= cut.
# A path omits descendants supplied by already chosen primes, including
# children not chosen as the minimum.
tail = [removable_tail(p) for p,_,_ in cands]+[removable_tail(LIMIT+1)]
states = survivors = 0
examples = []

def search(i,present,consumed,product,added):
    global states,survivors
    states+=1
    if states>STOP or product>HIGH:
        return
    free = (present & ~consumed).bit_count()
    while i<len(cands):
        p,deps,bit = cands[i]
        if product*exp(tail[i]+free*log1p(2/(p-1))) < LOW:
            return
        if not deps & ~present and not deps & consumed:
            search(i+1,present | bit,consumed | deps,product*(1+1/p),added+[p])
            if states>STOP:
                return
        i+=1
    if product*exp(tail[-1]+free*log1p(2/LIMIT)) >= LOW:
        survivors+=1
        if len(examples)<6:
            examples.append((product,added,free))

search(0,fixed,used,prefix_product,[])
print('states',states,'survivors',survivors,flush=True)
print('first examples',examples,flush=True)
