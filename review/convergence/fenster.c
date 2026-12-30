/* Spaete, stark unausgeglichene Fenster bis in einen Endverlauf verfolgen.
   Startfenster bei N=m^2 mit normierten Differenzen (uA,uC,uB) zufaellig,
   danach nur Originalrekursion. Misst zusaetzlich Kontaktgroesse F. */
extern int printf(const char*,...);
extern int atoi(const char*);
extern long long atoll(const char*);
extern double atof(const char*);
typedef long long I; typedef unsigned long long U;
static double sq(double x){return __builtin_sqrt(x);}
static double X(double u){return u>=0?(u+sq(u*u+4))/2:2/(sq(u*u+4)-u);}
typedef struct {I w[6]; I n;} State;
static I events;
static int next(State*s,I limit){ /* 1 = Ereignis, 0 = Grenze erreicht */
    I n=s->n; if(n>=limit)return 0;
    I skip=(limit-n)/6; int top=limit-n<6?(int)(limit-n):6;
    for(int k=0;k<top;k++){
        I i=n+k; int j=(int)(i%6);
        I M=i-2+s->w[(j+5)%6]+s->w[(j+4)%6],D=s->w[(j+3)%6];
        I v=1+M/D;
        if(v!=s->w[j]){s->w[j]=v;s->n=i+1;++events;return 1;}
        I r=(v*D-M+5)/6; if(r<skip)skip=r;
    }
    if(top<6){s->n=limit;return 0;}
    if(skip<1)skip=1;
    s->n=n+6*skip; return 1;
}
static const int T[8][3]={{1,2,0},{0,0,-1},{-1,-2,-1},{1,-1,0},{-1,-1,1},{-1,0,0},{-1,-1,-1},{1,0,2}};
static int which(State*s,I m){
    I n=s->n,a=s->w[(n-3)%6]-1-m,b=s->w[(n-2)%6]-1-m,c=s->w[(n-1)%6]-1-m;
    for(int i=0;i<8;i++)if(a==T[i][0]&&b==T[i][1]&&c==T[i][2])return i;
    return -1;
}
static U seed; static U rnd(void){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
static double uni(void){return (double)(rnd()>>11)/9007199254740992.0;}
static double Fc(double a,double b){double p=a>0?a:0,q=b<0?-b:0,r=p<q?p:q;return 2*a*a+b*b-0.7*p*r;}
int main(int ac,char**av){
    seed=(U)atoll(av[1])*0x9E3779B97F4A7C15ULL+1; int runs=atoi(av[2]); I m0=atoll(av[3]); double amp=atof(av[4]); int mode=atoi(av[5]);
    double maxlog=0,maxup=-1; I bad=0,count[8]={0}; I contacts=0; double upF=0;
    for(int r=0;r<runs;r++){
        double u[3];
        if(mode==0)for(int i=0;i<3;i++)u[i]=amp*(2*uni()-1);
        else {double c=amp*(2*uni()-1);for(int i=0;i<3;i++)u[i]=c+0.02*(2*uni()-1);}
        double big=1;for(int i=0;i<3;i++){double b=X(u[i]>0?u[i]:-u[i]);if(b>big)big=b;}
        I m=(I)(m0*big);m-=m%6; I N=m*m; State s;
        /* u[0]=u_A, u[1]=u_C, u[2]=u_B */
        s.w[0]=(I)(m*X(u[0]));s.w[1]=(I)(m*X(-u[1]));s.w[2]=(I)(m*X(u[2]));
        for(int j=3;j<6;j++){I i=N+j;s.w[j]=1+(i-2+s.w[j-1]+s.w[j-2])/s.w[j-3];}
        s.n=N+6;
        I mm=m+6-(m%6); int q=-1; I cap=(I)4e16;
        double lastF=1e300; int o1=9,o2=9,o3=9;
        for(;;){
            I lim=mm*mm; if(lim>cap)break;
            while(next(&s,lim)){
                /* Kontakte: Vorzeichenwechsel einer der drei Paardifferenzen */
                I a=s.w[0]-s.w[3],c=s.w[4]-s.w[1],b=s.w[2]-s.w[5];
                int t1=(a>c)-(a<c),t2=(c>b)-(c<b),t3=(b>a)-(b<a);
                if(o1!=9&&((t1&&t1!=o1)||(t2&&t2!=o2)||(t3&&t3!=o3))){
                    double rt=sq((double)s.n); double A,B;
                    if(t1&&t1!=o1){A=0.5*(a+c)/rt;B=b/rt;}
                    else if(t2&&t2!=o2){A=0.5*(c+b)/rt;B=a/rt;}
                    else {A=0.5*(a+b)/rt;B=c/rt;}
                    if(A<B){A=-A;B=-B;}
                    double f=Fc(A,B); ++contacts;
                    double e=2*(sq(A*A+4)-2)+sq(B*B+4)-2;
                    if(e>1e-3&&lastF<1e299){double d=(f-lastF)*rt; if(d>upF)upF=d;}
                    lastF=f;
                }
                if(t1)o1=t1; if(t2)o2=t2; if(t3)o3=t3;
            }
            q=which(&s,mm); if(q>=0)break;
            mm+=6;
        }
        if(q<0){++bad;printf("OFFEN %g %g %g\n",u[0],u[1],u[2]);continue;}
        ++count[q]; double l=__builtin_log((double)s.n/(double)N); if(l>maxlog)maxlog=l;
    }
    printf("m0 %lld amp %g laeufe %d offen %lld max log(n/N) %.3f Ereignisse %lld Kontakte %lld groesster Anstieg F*sqrt(n) %.3f Endverlaeufe",m0,amp,runs,bad,maxlog,events,contacts,upF);
    for(int i=0;i<8;i++)printf(" %lld",count[i]); printf("\n");
    return 0;
}
