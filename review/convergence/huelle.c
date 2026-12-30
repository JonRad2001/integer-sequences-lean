/* Unabhaengige Einschliessung aller Uebergaenge (a,a,b) -> (c,d,d).
   Anders als test372983Crossings.c:
   - Parameter ist die Weglaenge s = xi+eta+zeta (Summe der drei Fortschritte),
     nicht die Luecke g. Alle Anteile liegen dadurch in [0,1].
   - relative Koordinaten x=al+xi, y=al-eta, z=al-1+zeta (Einheit g0).
   - Kompaktifizierung p=g0/(1+g0), q=1/(1+g0) statt rho.
   - Raten ueber theta=Y/X und beta/X statt ueber X,Y einzeln.
   - Gleitkomma mit ausdruecklicher Aufweitung (Rundungsfehler 2^-53 je
     Operation, Aufweitung 1e-12) statt Festkomma.
   Aufruf: huelle a0 a1 na i0 i1 p0 p1 np maxstufe schritte0 */
extern int printf(const char*,...);
extern int atoi(const char*);
extern double atof(const char*);
typedef long long I;
#define INF 1e300
#define EPS 1e-12
static double sq(double x){return __builtin_sqrt(x);}
static double mn(double a,double b){return a<b?a:b;}
static double mx(double a,double b){return a>b?a:b;}
static double fl(double x){return __builtin_floor(x+1e-9);}
static double ce(double x){return __builtin_ceil(x-1e-9);}
typedef struct{double l,h;} V;
typedef struct{V u,b,X,Y,R,th;} Slot;
static double Xf(double u,double q){double r=sq(u*u+4*q*q);return u>=0?(r+u)/2:(q==0?0:2*q*q/(r-u));}
static double thf(double u,double q){ /* (Y/X) */
    if(q==0)return u>0?0:INF;
    double r=u/q; double s=sq(r*r+4); double y=r>0?2/(s+r):(s-r)/2; return y*y;
}
static Slot slot(double ul,double uh,double bl,double bh,V q){
    Slot s; s.u.l=ul-EPS;s.u.h=uh+EPS;s.b.l=mx(0,bl-EPS);s.b.h=mx(0,bh)+EPS;
    ul=s.u.l;uh=s.u.h;
    s.X.l=Xf(ul,q.l)*(1-EPS);s.X.h=Xf(uh,q.h)*(1+EPS)+1e-300;
    s.Y.l=Xf(-uh,q.l)*(1-EPS);s.Y.h=Xf(-ul,q.h)*(1+EPS)+1e-300;
    double m=(ul<=0&&uh>=0)?0:mn(__builtin_fabs(ul),__builtin_fabs(uh)),M=mx(__builtin_fabs(ul),__builtin_fabs(uh));
    s.R.l=sq(m*m+4*q.l*q.l)*(1-EPS);s.R.h=sq(M*M+4*q.h*q.h)*(1+EPS);
    s.th.l=thf(uh,uh>0?q.l:q.h)*(1-EPS);s.th.h=thf(ul,ul>0?q.h:q.l);if(s.th.h<INF)s.th.h*=(1+EPS);
    return s;
}
static int PMAX=24;
static I nslow,nfast,nfallback;
static V slow(const Slot*s){
    V v={INF,0};
    double b0=s->b.l/s->X.h,b1=s->X.l>0?s->b.h/s->X.l:INF;
    double t0=s->th.l,t1=s->th.h; int P;
    if(b0>1)b0=1;
    for(P=1;P<=PMAX;P++){
        if(t1>=1e6)break;
        double qa=mx(0,ce(P*t0-1+b0)),qb=fl(P*t1);
        if(qb-qa>24)break;
        int stop=0;
        for(double Q=qa;Q<=qb;Q+=1){
            double lo=P*t0-Q,hi=P*t1-Q;
            if(lo>1e-10&&hi<1-b1-1e-10)stop=1;
            hi=mn(hi,1-b0)+1e-10;lo-=1e-10;
            if(hi<=0||lo>hi)continue;
            double a=0.5+Q/hi,b=Q==0?0.5:(lo>0?0.5+Q/lo:INF);
            v.l=mn(v.l,a);v.h=mx(v.h,b);
        }
        if(stop)goto fertig;
    }
    ++nfallback;
    {double c=1-b0+1e-10; double a=mx(0.5,P*t0/c-0.5); v.l=mn(v.l,a);v.h=INF;}
fertig:
    /* beta>u im ganzen Gebiet erzwingt Q>=1, also v>=3/2 */
    if(s->b.l>s->u.h)v.l=mx(v.l,1.5);
    v.l=mn(v.l,1e200);
    v.l=v.l*s->R.l*(1-EPS); v.h=v.h>=INF?INF:v.h*s->R.h*(1+EPS);
    return v;
}
static V fast(const Slot*s){
    V v={0,0};
    if(s->b.h<s->X.l)return v;
    double h=s->b.h+s->Y.h;
    if(s->X.l>0)h=mn(h,fl((s->b.h+s->Y.h)/s->X.l)*s->X.h);
    if(s->Y.l>0)h=mn(h,(fl(s->b.h/s->Y.l)+1)*s->Y.h);
    double l=0;
    if(s->b.l>s->X.h){
        l=mx(s->b.l-s->X.h,mx(s->X.l,s->Y.l));
        l=mx(l,(ce(s->b.l/s->X.h)-1)*s->X.l);
        l=mx(l,ce((s->b.l-s->X.h)/s->Y.h)*s->Y.l);
    }
    v.l=l*s->R.l*(1-EPS);v.h=h*s->R.h*(1+EPS);
    return v;
}
/* Anteil der Groesse k am Gesamtfortschritt: untere/obere Grenze im Gebiet */
static double frac(V*p,int k,int up){
    double a=up?p[k].h:p[k].l, r=0;
    for(int i=0;i<3;i++)if(i!=k)r+=up?p[i].l:p[i].h;
    if(up){ if(a<=0)return 0; if(a>=INF)return 1; return mn(1,a/(a+r)+EPS); }
    if(r>=INF)return 0; if(r<=0)return 1; if(a>=1e199)return 1; return mx(0,a/(a+r)-EPS);
}
static double anteil(V al,V p,V q,V xi,V et,V ze,V sg,int k,int up){
    /* Ebene xi+eta+zeta = s in [sg], Luecke 1-eta-zeta>=0, alles >=0 */
    for(int r=0;r<2;r++){
        xi.l=mx(xi.l,sg.l-et.h-ze.h);xi.h=mn(xi.h,sg.h-et.l-ze.l);
        et.l=mx(et.l,sg.l-xi.h-ze.h);et.h=mn(et.h,sg.h-xi.l-ze.l);
        ze.l=mx(ze.l,sg.l-xi.h-et.h);ze.h=mn(ze.h,sg.h-xi.l-et.l);
        et.h=mn(et.h,1-ze.l);ze.h=mn(ze.h,1-et.l);
    }
    if(xi.l>xi.h+EPS||et.l>et.h+EPS||ze.l>ze.h+EPS)return up?0:1; /* leeres Gebiet */
    V bx={mx(1-et.h-ze.h,1-sg.h+xi.l),mn(1-et.l-ze.l,1-sg.l+xi.h)};
    V bz={mx(xi.l+et.l,sg.l-ze.h),mn(xi.h+et.h,sg.h-ze.l)};
    V by={mx(1+xi.l-ze.h,bx.l+bz.l),mn(1+xi.h-ze.l,bx.h+bz.h)};
    if(bx.h<-EPS)return up?0:1;
    /* Ortskoordinaten */
    double x0=al.l+xi.l,x1=al.h+xi.h,y0=al.l-et.h,y1=al.h-et.l,z0=al.l-1+ze.l,z1=al.h-1+ze.h;
#define LO(w) ((w)>=0?(w)*p.l:(w)*p.h)
#define HI(w) ((w)>=0?(w)*p.h:(w)*p.l)
    Slot s[3];
    s[0]=slot(LO(x0),HI(x1),mx(0,bx.l)*p.l,mx(0,bx.h)*p.h,q);
    s[1]=slot(LO(-y1),HI(-y0),mx(0,by.l)*p.l,mx(0,by.h)*p.h,q);
    s[2]=slot(LO(z0),HI(z1),mx(0,bz.l)*p.l,mx(0,bz.h)*p.h,q);
    double res=up?0:1; int any=0;
    if(s[0].b.l<=s[0].X.h&&s[1].b.l<=s[1].X.h&&s[2].b.l<=s[2].X.h){
        V r[3]={slow(s),slow(s+1),slow(s+2)}; ++nslow; any=1; res=frac(r,k,up);
    }
    if(s[0].b.h>=s[0].X.l||s[1].b.h>=s[1].X.l||s[2].b.h>=s[2].X.l){
        V r[3]={fast(s),fast(s+1),fast(s+2)}; ++nfast; double f=frac(r,k,up);
        res=any?(up?mx(res,f):mn(res,f)):f;
    }
    return res;
}
static double F(double a,double b){double P=a>0?a:0,Q=b<0?-b:0,r=P<Q?P:Q;return 2*a*a+b*b-0.7*P*r;}
static double fmin_start(double a,double b){ /* min F(al,al-1) auf [a,b]: faellt bis 10/23, dann steigend */
    double m=10.0/23; if(a<=m&&m<=b)return 13.0/23-1e-12; return mn(F(a,a-1),F(b,b-1))-1e-12;
}
static double worst=1e300; static double wa,wp;
/* 1 = bewiesen */
static int prove(double a0,double a1,double p0,double p1,double D){
    /* Vergleich mit gemeinsamem al: Teilintervalle von al nur im Endvergleich */
    V al={a0,a1},p={p0,p1},q={1-p1,1-p0};
    if(q.l<0)q.l=0;
    V xi={0,0},et={0,0},ze={0,0}; double s=0; double marge=1e300;
    for(int it=0;it<200000;it++){
        V sg={s,s+D};
        double xl=anteil(al,p,q,(V){xi.l,xi.l+D},(V){et.l,et.h+D},(V){ze.l,ze.h+D},sg,0,0);
        double xh=anteil(al,p,q,(V){xi.h,xi.h+D},(V){et.l,et.h+D},(V){ze.l,ze.h+D},sg,0,1);
        double el=anteil(al,p,q,(V){xi.l,xi.h+D},(V){et.l,et.l+D},(V){ze.l,ze.h+D},sg,1,0);
        double eh=anteil(al,p,q,(V){xi.l,xi.h+D},(V){et.h,et.h+D},(V){ze.l,ze.h+D},sg,1,1);
        double zl=anteil(al,p,q,(V){xi.l,xi.h+D},(V){et.l,et.h+D},(V){ze.l,ze.l+D},sg,2,0);
        double zh=anteil(al,p,q,(V){xi.l,xi.h+D},(V){et.l,et.h+D},(V){ze.h,ze.h+D},sg,2,1);
        V nx={xi.l+D*xl-1e-14,xi.h+D*xh+1e-14},ne={et.l+D*el-1e-14,et.h+D*eh+1e-14},nz={ze.l+D*zl-1e-14,ze.h+D*zh+1e-14};
        /* moegliche Endkontakte in diesem Schritt: 1-eta-zeta=0, xi=s'-1 */
        double c0=mx(s,1+xi.l)-1,c1=mn(s+D,1+nx.h)-1; /* xi am Kontakt */
        double d0=mx(et.l,1-nz.h),d1=mn(ne.h,1-ze.l); /* eta am Kontakt */
        if(c0<=c1+EPS&&d0<=d1+EPS){
            int parts=8; double w=(a1-a0)/parts;
            for(int i=0;i<parts;i++){
                double A=a0+i*w,B=A+w,m=fmin_start(A,B);
                double cl=A+c0,ch=B+c1,dl=A-d1,dh=B-d0;
                double M=mx(mx(F(-dl,-cl),F(-dl,-ch)),mx(F(-dh,-cl),F(-dh,-ch)))+1e-12;
                if(M>=m)return 0;
                marge=mn(marge,(m-M)/m);
            }
        }
        s+=D;
        for(int r=0;r<2;r++){
            nx.l=mx(nx.l,s-ne.h-nz.h);nx.h=mn(nx.h,s-ne.l-nz.l);
            ne.l=mx(ne.l,s-nx.h-nz.h);ne.h=mn(ne.h,s-nx.l-nz.l);
            nz.l=mx(nz.l,s-nx.h-ne.h);nz.h=mn(nz.h,s-nx.l-ne.l);
            nx.l=mx(nx.l,s-1); /* nur Wege mit Luecke >= 0 laufen weiter */
        }
        if(nx.l>nx.h+1e-13||ne.l>ne.h+1e-13||nz.l>nz.h+1e-13){
            if(marge<worst){worst=marge;wa=0.5*(a0+a1);wp=0.5*(p0+p1);}
            return 1;
        }
        xi=nx;et=ne;ze=nz;
        if(s>8)return 0;
    }
    return 0;
}
static I tested[16],passed[16],unmet; static int maxd,steps0;
static void cover(double a,double b,double p,double r,int d){
    ++tested[d]; int st=steps0<<(d>1?d-1:0);
    if(prove(a,b,p,r,1.0/st)){++passed[d];return;}
    if(d>=maxd){++unmet; if(unmet<20)printf("offen al [%.9g,%.9g] p [%.9g,%.9g]\n",a,b,p,r);return;}
    double m=0.5*(a+b),u=0.5*(p+r);
    cover(a,m,p,u,d+1);cover(m,b,p,u,d+1);cover(a,m,u,r,d+1);cover(m,b,u,r,d+1);
}
int main(int ac,char**av){
    double A0=atof(av[1]),A1=atof(av[2]);int na=atoi(av[3]),i0=atoi(av[4]),i1=atoi(av[5]);
    double P0=atof(av[6]),P1=atof(av[7]);int np=atoi(av[8]);maxd=atoi(av[9]);steps0=atoi(av[10]);
    for(int i=i0;i<i1;i++)for(int j=0;j<np;j++)
        cover(A0+(A1-A0)*i/na,A0+(A1-A0)*(i+1)/na,P0+(P1-P0)*j/np,j+1==np?P1:P0+(P1-P0)*(j+1)/np,0);
    I t=0;for(int d=0;d<=maxd;d++)t+=tested[d];
    printf("Streifen %d-%d Kaesten %lld offen %lld kleinste relative Reserve %.5f bei al %.5f p %.5f |",i0,i1,t,unmet,worst,wa,wp);
    for(int d=0;d<=maxd;d++)printf(" %lld/%lld",passed[d],tested[d]);
    printf("\n");
    return unmet!=0;
}
