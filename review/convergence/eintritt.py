"""Ab welchem Index halten die acht Repraesentanten die Schranken floor(sqrt n)-2 <= f(n) <= floor(sqrt n)+4 ein?"""
from math import isqrt
S=[(1,1,1),(1,1,5),(1,1,2),(1,1,11),(1,5,5),(1,7,8),(1,2,8),(4,4,5)]
N=200000
for s in S:
    f=[None,*s]
    for n in range(4,N+1): f.append((n+f[n-1]+f[n-2])//(1+f[n-3]))
    lo=[n for n in range(1,N+1) if f[n]<isqrt(n)-2]; hi=[n for n in range(1,N+1) if f[n]>isqrt(n)+4]
    print(s,"untere Schranke zuletzt verletzt bei",lo[-1] if lo else None,"| obere zuletzt bei",hi[-1] if hi else None,
          "| Beispiel n, f(n):",(hi[-1],f[hi[-1]]) if hi else (lo[-1],f[lo[-1]]) if lo else None)
