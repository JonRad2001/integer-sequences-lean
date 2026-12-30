/* Direkter Test der lokalen Geschwindigkeitsgesetze aus Abschnitt 2 und 3.
   Fuer zufaellige Grenzlagen x>y>z wird ein kurzes Stueck der Originalrekursion
   gerechnet. Verglichen wird mit
     langsam (alle beta<X): p = R*v, v aus erster Rueckkehr (exakt, ein Punkt)
     schnell (ein beta>X):  Schranken fuer mittleres W aus (12) mit Ganzzahligkeit,
                            Stillstand aller Plaetze mit beta<X.
   Aufruf: tempo seed anzahl m */
extern int printf(const char*,...);
extern int atoi(const char*); extern long long atoll(const char*);
typedef long long I; typedef unsigned long long U;
static double sq(double x){return __builtin_sqrt(x);}
static double X(double u){return u>=0?(u+sq(u*u+4))/2:2/(sq(u*u+4)-u);}
static double fa(double x){return x<0?-x:x;}
static double mn3(double a,double b,double c,double d){if(b<a)a=b;if(c<a)a=c;if(d<a)a=d;return a;}
static U seed; static U rnd(void){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
static double uni(void){return (double)(rnd()>>11)/9007199254740992.0;}
typedef struct{I w[6];I n;}State;
static void go(State*s,I limit){
    while(s->n<limit){
        I n=s->n,skip=(limit-n)/6;int hit=0,top=limit-n<6?(int)(limit-n):6;
        for(int k=0;k<top;k++){I i=n+k;int j=(int)(i%6);
            I M=i-2+s->w[(j+5)%6]+s->w[(j+4)%6],D=s->w[(j+3)%6],v=1+M/D;
            if(v!=s->w[j]){s->w[j]=v;s->n=i+1;hit=1;break;}
            I r=(v*D-M+5)/6;if(r<skip)skip=r;}
        if(hit)continue; if(top<6){s->n=limit;return;}
        if(skip<1)skip=1; s->n=n+6*skip;}
}
int main(int ac,char**av){
    seed=(U)atoll(av[1])*0x9E3779B97F4A7C15ULL+1; int cnt=atoi(av[2]); I m=atoll(av[3]); m-=m%6;
    int ns=0,nf=0,skipd=0; double es=0,ef=0,eq=0; int multi=0;int reso=0; double tight=1e9;
    static int kinds[64][64]; int nk=0; int bad=0;double drift[3];
    for(int r=0;r<cnt;r++){
        double u[3];double amp=uni()<0.5?0.8:4;
        do{for(int i=0;i<3;i++)u[i]=amp*(2*uni()-1);}while(!(u[0]>u[1]&&u[1]>u[2]));
        double x=u[0],y=u[1],z=u[2];
        double d[3]={x,-y,z},be[3]={y-z,x-z,x-y};
        State s;I N=m*m; s.w[0]=(I)(m*X(x));s.w[1]=(I)(m*X(-y));s.w[2]=(I)(m*X(z));
        for(int j=3;j<6;j++){I i=N+j;s.w[j]=1+(i-2+s.w[j-1]+s.w[j-2])/s.w[j-3];}
        s.n=N+6; int fast=0,near=0;
        for(int i=0;i<3;i++){if(be[i]>X(d[i]))fast++;if(fa(be[i]-X(d[i]))<0.02)near=1;}
        if(near){++skipd;continue;}
        if(fast){ /* Fuellt P*theta mod 1 fuer P<=200 den Kreis mit Luecken < (1-beta/X)/2 ? Sonst Resonanz */
            int res=0;
            for(int i=0;i<3&&!res;i++){double Xi=X(d[i]);if(be[i]>=Xi)continue;double w=0.5*(1-be[i]/Xi),th=1/(Xi*Xi);
                static double pt[202];int n=0;for(int P=0;P<=200;P++){double f=P*th;f-=__builtin_floor(f);int k=n++;while(k>0&&pt[k-1]>f){pt[k]=pt[k-1];--k;}pt[k]=f;}
                double g=1-pt[n-1]+pt[0];for(int k=1;k<n;k++)if(pt[k]-pt[k-1]>g)g=pt[k]-pt[k-1];
                if(g>w)res=1;}
            if(res){++reso;continue;}
        }
        if(fast){
            /* Aufwaermen 300 Perioden, dann 3000 Perioden messen (Drift ~ 3000/m) */
            go(&s,N+6+6*300); I a[3]={s.w[3],s.w[4],s.w[5]},A[3]={s.w[0],s.w[1],s.w[2]};
            int per=3000; go(&s,N+6+6*(300+per));
            for(int i=0;i<3;i++){
                double Xi=X(d[i]),Yi=1/Xi; double e=(double)(a[i]-s.w[3+i])/per,dd=(double)(s.w[i]-A[i])/per;
                double W1=e*Xi,W2=dd*Yi;
                if(be[i]<Xi){ if(fa(W1)>0.05||fa(W2)>0.05){++bad;printf("BEWEGT %g %g %g platz %d W %g %g\n",x,y,z,i,W1,W2);} }
                else{
                    double lo=be[i]-Xi,hi=be[i]+Yi;
                    double el=__builtin_floor(be[i]/Xi-1e-9),eh=__builtin_floor((be[i]+Yi)/Xi+1e-9); if(el<1)el=1;
                    double dl=__builtin_ceil((be[i]-Xi)/Yi),dh=__builtin_floor(be[i]/Yi)+1; if(dl<1)dl=1;
                    if(el*Xi>lo)lo=el*Xi; if(dl*Yi>lo)lo=dl*Yi; if(eh*Xi<hi)hi=eh*Xi; if(dh*Yi<hi)hi=dh*Yi;
                    if(fa(W1-W2)>eq)eq=fa(W1-W2);
                    double W=W1; double tol=0.01*(1+Xi+Yi);
                    if(W<lo-tol||W>hi+tol){++bad;printf("AUSSERHALB %g %g %g platz %d W %g [%g,%g]\n",x,y,z,i,W,lo,hi);}
                }
            }
            ++nf; if(fast>1)++multi;
        }else{
            double v[3];int ok=1;int PP[3],QQ[3];double mind[3]={9,9,9};
            for(int i=0;i<3;i++){double Xi=X(d[i]),Yi=1/Xi;int f=0;
                for(int P=1;P<60&&!f;P++){double Q=__builtin_floor(P*Yi/Xi);double D=P*Yi-Q*Xi; mind[i]=mn3(mind[i],D,fa(D-(Xi-be[i])),Xi-D);
                    if(D<0.01||fa(D-(Xi-be[i]))<0.01||Xi-D<0.01){break;}
                    if(D<Xi-be[i]){v[i]=P*Yi/D;PP[i]=P;QQ[i]=(int)Q;f=1;}}
                if(!f)ok=0;}
            if(!ok){++skipd;continue;}
            /* Drift: groesste Rate mal Messdauer, wirkt auf D mit Faktor hoechstens 3(P+Q+1) */
            {double rm=0;for(int i=0;i<3;i++){double g=v[i]*(X(d[i])+1/X(d[i]));if(g>rm)rm=g;}
             for(int i=0;i<3;i++)drift[i]=3*(PP[i]+QQ[i]+1)*rm*220/(double)m; int zu=0;for(int i=0;i<3;i++)if(drift[i]>0.02*mind[i])zu=1; if(zu){++skipd;continue;}}
            go(&s,N+6+20*m);State e=s; I T=200*m; go(&s,N+6+20*m+T);
            for(int i=0;i<3;i++){
                double Xi=X(d[i]); double got=(double)(s.w[i]-e.w[i])/200.0; /* dU pro m Indizes = P/D */
                double want=v[i]*Xi; /* P/D = (PY/D)*X */
                double er=fa(got-want)/want; if(er>es)es=er; if(er>0.03){++bad;printf("TEMPO %g %g %g platz %d %g statt %g (P,Q)=(%d,%d)\n",x,y,z,i,got,want,PP[i],QQ[i]);}
                if(PP[i]<64&&QQ[i]<64&&!kinds[PP[i]][QQ[i]]){kinds[PP[i]][QQ[i]]=1;++nk;}
            }
            ++ns;
        }
    }
    printf("langsam %d (groesste rel. Abweichung %.5f, %d verschiedene (P,Q)) schnell %d davon mehrere schnelle Plaetze %d (groesste |dY-eX| %.5f) uebersprungen %d Resonanz %d Verstoesse %d\n",ns,es,nk,nf,multi,eq,skipd,reso,bad);
    return bad!=0;
}
