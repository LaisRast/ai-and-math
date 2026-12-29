"""Facets of the convex hull of a finite set of rational points, by brute force in exact integer arithmetic."""
from fractions import Fraction as Fr
from itertools import combinations
from math import lcm

def facets(pts,dim):
    """facets of conv(pts), full-dimensional, brute force, exact; returns list of masks"""
    n=len(pts);L=[]
    for p in pts:
        l=1
        for x in p:l=lcm(l,Fr(x).denominator)
        L.append([int(Fr(x)*l) for x in p]+[l])
    out=set()
    for c in combinations(range(n),dim):
        m=sum(1<<i for i in c)
        if any(m&f==m for f in out):continue
        # normal by cofactors
        h=normal([L[i] for i in c])
        if h is None:continue
        v=[sum(a*b for a,b in zip(h,q)) for q in L]
        if all(x>=0 for x in v) or all(x<=0 for x in v):
            out.add(sum(1<<i for i in range(n) if v[i]==0))
    return sorted(out)

def normal(M):
    # kernel vector of a (d) x (d+1) integer matrix by fraction-free elimination; None if rank < d
    M=[r[:] for r in M];d=len(M);piv=[];r=0;pr=1
    for c in range(d+1):
        p=next((i for i in range(r,d) if M[i][c]),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r]
        for i in range(d):
            if i!=r and M[i][c]:
                a,b=M[r][c],M[i][c]
                M[i]=[a*x-b*y for x,y in zip(M[i],M[r])]
        piv.append(c);r+=1
        if r==d:break
    if r<d:return None
    free=next(c for c in range(d+1) if c not in piv);l=1
    for i,c in enumerate(piv):l=lcm(l,M[i][c])
    h=[0]*(d+1);h[free]=l
    for i,c in enumerate(piv):h[c]=-M[i][free]*l//M[i][c]
    return h
