"""Was passiert ohne Abrundung? b_n=(n-2+b_{n-1}+b_{n-2})/b_{n-3} in reellen Zahlen (Kontrolle: mit Abrundung wie im Original)."""
from math import sqrt
def lauf(start,rund,N):
    a,b,c=start; aus={}; lo,hi=9e9,0; grenzen=[10**k for k in range(3,8) if 10**k<=N]
    for n in range(4,N+1):
        q=(n-2+c+b)/a if not rund else 1+(n-2+c+b)//a
        a,b,c=b,c,q
        for g in grenzen:
            if g-60<=n<=g:
                r=q/sqrt(n)
                if n==g-60: lo,hi=9e9,0
                lo=min(lo,r); hi=max(hi,r)
                if n==g: aus[g]=(round(lo,4),round(hi,4))
    return aus
for s in [(2,3,5),(2,2,12),(5,5,6),(1,9,2)]:
    print(s,"ohne Abrundung, kleinster und groesster Quotient b_n/sqrt(n) in 61 Stellen:",lauf(s,False,3*10**6))
    print(s,"mit Abrundung:",lauf(s,True,10**6))
f=[None,1,1,11]
for n in range(4,120): f.append((n+f[n-1]+f[n-2])//(1+f[n-3]))
print("(1,1,11): f(104) =",f[104],"erlaubt waere mindestens 8; f(107) =",f[107],"erlaubt waere hoechstens 14")
