/* Unabhaengige Simulation einzelner Uebergaenge zwischen Kontakten.
   Kern ist nur die Originalrekursion b_n = 1+floor((n-2+b_{n-1}+b_{n-2})/b_{n-3}).
   Aufruf: bogen k0 k1 basis  -> alpha-Zeilen k0..k1-1 eines Rasters.
   Ausgabe je Zeile: groesstes Verhaeltnis F(Ende)/F(Anfang) und Ort. */
extern int printf(const char*,...);
extern int atoi(const char*);
extern double atof(const char*);
typedef long long I;
static double sq(double x){return __builtin_sqrt(x);}
static double X(double u){return u>=0?(u+sq(u*u+4))/2:2/(sq(u*u+4)-u);}
static double F(double a,double b){
    double p=a>0?a:0,q=b<0?-b:0,r=p<q?p:q;
    return 2*a*a+b*b-0.7*p*r;
}
/* Ein Schritt zum naechsten Ereignis. w[j] gehoert zu Index n+j. n ist durch
   den Rest gegeben, Slot j wird an Indizes == j mod 6 geschrieben. */
typedef struct {I w[6]; I n;} State; /* n = naechster Index, Slot n%6 */
static I steps;
static void next(State*s,I limit){
    /* ueberspringt volle Sechserbloecke ohne Aenderung, sonst Einzelschritt */
    I skip=(limit-s->n)/6; if(skip<0)skip=0;
    I n=s->n;
    for(int k=0;k<6;k++){
        I i=n+k; int j=i%6;
        I M=i-2+s->w[(j+5)%6]+s->w[(j+4)%6], D=s->w[(j+3)%6];
        I v=1+M/D;
        if(v!=s->w[j]){ s->w[j]=v; s->n=i+1; ++steps; return; }
        I rest=v*D-M; /* bleibt fuer M+6r < v*D */
        I r=(rest+5)/6; if(r<skip)skip=r;
    }
    if(skip<1)skip=1;
    s->n=n+6*skip;
}
static int run(double x,double y,double z,I m,double*c,double*d,double*lt){
    /* Start mit m*m == 0 mod 6 -> m durch 6 teilbar, Slots 0..5 = A,c,B,a,C,b */
    State s; I N=m*m; s.n=N+3;
    s.w[0]=(I)(m*X(x)); s.w[1]=(I)(m*X(-y)); s.w[2]=(I)(m*X(z));
    /* erste Fuellung der Gegenplaetze mit der Rekursion */
    for(int j=3;j<6;j++){I i=N+j;s.w[j]=1+(i-2+s.w[j-1]+s.w[j-2])/s.w[j-3];}
    s.n=N+6;
    I limit=400*N; I guard=0;
    while(s.n<limit){
        next(&s,limit);
        I dy=s.w[4]-s.w[1],dz=s.w[2]-s.w[5];
        if(dy<=dz){
            double r=sq((double)s.n);
            *c=(s.w[0]-s.w[3])/r; *d=0.5*(dy+dz)/r; *lt=__builtin_log((double)s.n/(double)N);
            return 1;
        }
        if(++guard>2000000000LL)return 0;
    }
    return 0;
}
int main(int ac,char**av){
    int k0=atoi(av[1]),k1=atoi(av[2]); I base=atoi(av[3]); int na=atoi(av[4]),nr=atoi(av[5]);
    double amin=atof(av[6]),amax=atof(av[7]),rmin=atof(av[8]),rmax=atof(av[9]);
    for(int k=k0;k<k1;k++){
        double al=amin+(amax-amin)*(k+0.5)/na, best=-1,br=0,bc=0,bd=0,blt=0,maxlt=0;
        for(int q=0;q<nr;q++){
            double rho=rmin+(rmax-rmin)*(q+0.5)/nr, g=rho<=1?rho:1/(2-rho);
            double a=al*g,b=(al-1)*g;
            double e=(X(a)+X(-a)-2)*2+X(b)+X(-b)-2;
            if(e<1e-3)continue;
            double big=X(a);if(X(-a)>big)big=X(-a);if(X(b)>big)big=X(b);if(X(-b)>big)big=X(-b);
            I m=(I)(base*big);m-=m%6;
            double c,d,lt;
            if(!run(a,a,b,m,&c,&d,&lt)){printf("FAIL %g %g\n",al,rho);continue;}
            double f=F(-d,-c)/F(a,b);
            if(f>best){best=f;br=rho;bc=c;bd=d;blt=lt;}
            if(lt>maxlt)maxlt=lt;
        }
        printf("%.6f %.6f %.6f %.5f %.5f %.4f %.4f\n",al,br,best,bc,bd,blt,maxlt);
    }
    return 0;
}
