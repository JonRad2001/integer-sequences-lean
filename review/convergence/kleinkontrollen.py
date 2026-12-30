"""Exakte Kontrolle der von Hand geprueften Konstanten. Ganzzahlen und Brueche, nur (16) auf einem Gitter in Gleitkomma."""
from fractions import Fraction as Q
from math import sqrt
ok=lambda name,b: print(("ok      " if b else "FEHLER  ")+name) or b
R=[]
# Convergence 4.1
X=lambda u:(u+sqrt(u*u+4))/2; Rr=lambda u:sqrt(u*u+4)
sup=0
for i in range(0,1200):
    y=i/200; J=X(y)
    for k in range(0,400):
        x=y+(J-y)*k/400
        if y>0: sup=max(sup,Rr(x)/Rr(y)*min(y/Rr(y),(J-x)/(J+x)))
R.append(ok(f"(16) p_x/p_y <= 1/3, Gittermaximum {sup:.6f}",sup<=1/3+1e-12))
R.append(ok("Schnittpunkt: 9(t-1)^2(4t+1) <= (t+1)^4 auf [1,2], Gleichheit bei t=2",
   all(9*(t-1)**2*(4*t+1)<=(t+1)**4 for t in (1+Q(i,1000) for i in range(1001))) and 9*1*9==3**4))
f=lambda d:((4-d)/3)**2+2*d*d
R.append(ok("4.1 Fall d<=4a/7: Randwerte 16/9 und 96/49 < 2",f(Q(0))==Q(16,9) and f(Q(4,7))==Q(96,49)))
R.append(ok("4.2: 1-2t-25t^2/9 >= 1/4 fuer t=g/p <= 1/4",1-Q(1,2)-Q(25,144)>=Q(1,4)))
R.append(ok("5: g0<=1/256 widerspricht (4)",Q(3*25,4*256**2)<Q(1,1000)))
G=lambda a:2*a*a+(a-1)**2-Q(7,10)*max(a,0)*min(max(a,0),max(1-a,0))
R.append(ok("5.3: Minimum von F(alpha,alpha-1) ist 13/23 bei 10/23",G(Q(10,23))==Q(13,23) and all(G(Q(i,2300))>=Q(13,23) for i in range(-9200,2301))))
R.append(ok("6.2: 3*1,27*gamma^2 <= 1,905 < 2",3*Q(127,100)/2==Q(1905,1000)<2))
# Basin
R.append(ok("Basin: 2,5K+96 <= 3K-2 ab K=196",Q(5,2)*196+96<=3*196-2))
g=Q(96,100); R.append(ok("Basin: Rest 6g+50(1/g-g) geteilt durch g+1/g <= 10",(6*g+50*(1/g-g))/(g+1/g)<=10))
# TailClassification, jeweils M=G+11; Polynome vom Grad <=1 nach Kuerzen von G^2, daher genuegen zwei Stellen und die Steigung
def ab220(name,h): R.append(ok("Tail: "+name,h(220)>=0 and h(221)-h(220)>=0 and h(222)-2*h(221)+h(220)==0))
M=lambda G:G+11
ab220("D_A>=G-17",lambda G:G*G-30*M(G)-(G-17)**2)
ab220("D_A>=G-35",lambda G:G*G-60*M(G)-(G-35)**2)
ab220("(G-62)^2-50M>=(G-105)^2",lambda G:(G-62)**2-50*M(G)-(G-105)**2)
ab220("(G-107)^2-40M>=(G-162)^2",lambda G:(G-107)**2-40*M(G)-(G-162)**2)
ab220("(G-19)^2-40M>=(G-44)^2",lambda G:(G-19)**2-40*M(G)-(G-44)**2)
ab220("(G-46)^2-40M>=(G-75)^2",lambda G:(G-46)**2-40*M(G)-(G-75)**2)
ab220("hoechstens zwei gekoppelte Anstiege",lambda G:3*(4*G-304)-(6*G+69)-1)
R.append(ok("Tail: M^2<=G^2+20M erzwingt M<=G+11 (220<=G<=3000)",all((G+12)**2>G*G+20*(G+12) for G in range(220,3001))))
R.append(ok("Tail: M^2<=H^2+10M erzwingt M<=H+6 (13<=H<=3000)",all((H+7)**2>H*H+10*(H+7) for H in range(13,3001))))
R.append(ok("Tail: M^2<=219^2+110M erzwingt M<=280",281**2>219**2+110*281 and 280**2<=219**2+110*280))
R.append(ok("Tail 4.1: d^2/4+4d+20<27 fuer -8<=d<=1 und max_j(-(d-2j)^2/4+6j)<=3d+9",
   all(Q(d*d,4)+4*d+20<27 for d in range(-8,2)) and all(max(-Q((d-2*j)**2,4)+6*j for j in range(0,400))<=3*d+9 for d in range(-8,300))))
print("alle bestanden" if all(R) else "NICHT ALLE BESTANDEN")
