/* Direkter Test der von Hand bewiesenen Verlustschranken aus Abschnitt 4 von A372983Convergence.md.
 * abschnitt4 seed anzahl basis art    art 0: a>=b>=0, a/g in [1,60];  art 1: a=-p, 4<=p/g<=60
 * Behauptet:  art 0: c-a<=(a-d)/3 und Verlust>=min(2a^2/49, a g/6);  art 1: Verlust>=p g
 * Ausgabe: kleinster Verlust/(|a| g), groesstes (c-a)/(a-d) bei art 0, kleinster Quotient Verlust/behauptete Schranke */
typedef long long I; typedef unsigned long long U;
extern int printf(const char*,...); extern int atoi(const char*); extern double atof(const char*);
#define sq __builtin_sqrt
static U x_; static double uni(void){x_^=x_<<13;x_^=x_>>7;x_^=x_<<17;return (double)(x_>>11)/9007199254740992.0;}
static double X(double u){return u>=0?(u+sq(u*u+4))/2:2/(sq(u*u+4)-u);}
static double F(double a,double b){double p=a>0?a:0,q=b<0?-b:0;return 2*a*a+b*b-0.7*p*(p<q?p:q);}
static int run(double a,double b,I m,double*c,double*d){
    I w[6],N=m*m; w[0]=(I)(m*X(a));w[1]=(I)(m*X(-a));w[2]=(I)(m*X(b));
    for(int j=3;j<6;j++){I i=N+j;w[j]=1+(i-2+w[j-1]+w[j-2])/w[j-3];}
    I n=N+6,limit=50*N;
    while(n<limit){I skip=(limit-n)/6;int hit=0;
        for(int k=0;k<6;k++){I i=n+k;int j=(int)(i%6);I M=i-2+w[(j+5)%6]+w[(j+4)%6],D=w[(j+3)%6],v=1+M/D;
            if(v!=w[j]){w[j]=v;n=i+1;hit=1;break;}I r=(v*D-M+5)/6;if(r<skip)skip=r;}
        if(!hit)n+=6*(skip<1?1:skip);
        else{I dy=w[4]-w[1],dz=w[2]-w[5];if(dy<=dz){double r=sq((double)n);*c=(w[0]-w[3])/r;*d=0.5*(dy+dz)/r;return 1;}}}
    return 0;
}
int main(int ac,char**av){
    x_=(U)atoi(av[1])*0x9E3779B97F4A7C15ULL+5; int cnt=atoi(av[2]),art=atoi(av[4]),fail=0; double base=atof(av[3]),lo=1e9,q=-1e9,s=1e9;
    for(int r=0;r<cnt;r++){
        double p=0.08*__builtin_pow(60.0,uni()),k=(art?4:1)*__builtin_pow(art?15.0:60.0,uni()),g=p/k,a=art?-p:p,b=a-g,big=X(p+g),c,d; I m=(I)(base*big); m-=m%6;
        if(!run(a,b,m,&c,&d)){fail++;continue;}
        double L=F(a,b)-F(-d,-c),soll=art?p*g:(2*a*a/49<a*g/6?2*a*a/49:a*g/6);
        if(L/(p*g)<lo)lo=L/(p*g); if(L/soll<s)s=L/soll; if(!art&&(c-a)/(a-d)>q)q=(c-a)/(a-d);
    }
    printf("art %d Basis %.0f: %d Uebergaenge, ohne Ende %d, kleinster Verlust/(|a|g) %.4f, kleinster Verlust/Schranke %.3f",art,base,cnt,fail,lo,s); if(!art)printf(", groesstes (c-a)/(a-d) %.4f",q); printf("\n"); return 0;
}
