
/* Enthaltensein: simulierte Endkontakte (Originalrekursion) in beiden Einschliessungen */
#include "bau/huelle_teil.h"
#include "bau/original_teil.h"
static double Xs(double u){return u>=0?(u+sq(u*u+4))/2:2/(sq(u*u+4)-u);}
typedef unsigned long long Us; static Us seed; static Us rnd(void){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
static double uni(void){return (double)(rnd()>>11)/9007199254740992.0;}
static int run(double a,double b,I m,double*c,double*d){
    I w[6],N=m*m; w[0]=(I)(m*Xs(a));w[1]=(I)(m*Xs(-a));w[2]=(I)(m*Xs(b));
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
    seed=(Us)atoi(av[1])*0x9E3779B97F4A7C15ULL+1;int cnt=atoi(av[2]);double base=atof(av[3]);
    double wal=0,wrho=0,wm=0,wo=0,sm=0,so=0,bm=0,bo=0;int n1=0,n2=0,fail=0;
    for(int r=0;r<cnt;r++){
        double al=-4+5*uni(),rho=1.0/256+(2-1.0/256-0.02)*uni(),g=rho<=1?rho:1/(2-rho),p=g/(1+g);
        double a=al*g,b=(al-1)*g,big=Xs(a);if(Xs(-a)>big)big=Xs(-a);if(Xs(b)>big)big=Xs(b);if(Xs(-b)>big)big=Xs(-b);
        I m=(I)(base*big);m-=m%6;double c,d;if(!run(a,b,m,&c,&d)){++fail;continue;}c/=g;d/=g;
        got_c.l=got_d.l=1e300;got_c.h=got_d.h=-1e300;
        int k1=prove(al,al,p,p,1.0/512);
        if(k1){++n1;double e=mx(mx(got_c.l-c,c-got_c.h),mx(got_d.l-d,d-got_d.h));if(e*g>wm){wm=e*g;wal=al;wrho=rho;}sm+=got_c.h-got_c.l+got_d.h-got_d.l;if(got_d.h-got_d.l>bm)bm=got_d.h-got_d.l;}
        o_I A=(o_I)(al*o_S),R=(o_I)(rho*o_S);
        int k2=o_prove(A,A+1,R,R+1,512);
        if(k2){++n2;double S0=o_S,e=mx(mx(o_out_L/S0-c,c-o_out_H/S0),mx(o_out_A/S0-d,d-o_out_B/S0));if(e*g>wo)wo=e*g;so+=(o_out_H-o_out_L+o_out_B-o_out_A)/S0;}
    }
    printf("Basis %.0f Faelle %d ohne Ende %d | eigene: %d, groesster Austritt %.6f, mittlere Breite %.4f, groesste d-Breite %.4f | original: %d, groesster Austritt %.6f, mittlere Breite %.4f| schlechtester Fall alpha %.4f rho %.4f\n",base,cnt,fail,n1,wm,sm/n1,bm,n2,wo,so/n2,wal,wrho);
    return 0;
}
