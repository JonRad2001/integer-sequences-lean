/* Directed integer enclosures for crossings of A372983.
   cc -std=c99 -O3 test372983Crossings.c -o crossings
   Coordinates are integers in units 1/S. The only floating operation
   provides a guess for an integer square root, checked immediately. */
extern int printf(const char *,...);
typedef long long I;
enum { BITS=23, S=1<<BITS, PMAX=16 };
#define INF (2048LL*S)
typedef struct { I l,h; } Interval;
typedef struct { Interval u,b,x,y,r; } Data;
typedef struct { Interval x,y,z; } Box;
typedef struct { I h0,h1,t0,t1; } Units;
static I fast_count, slow_count, failure, least_gap;
static I mn(I a,I b){return a<b?a:b;}
static I mx(I a,I b){return a>b?a:b;}
static I ceil_pos(I a,I b){return a/b+(a%b!=0);}
static I down(I a,I b){return a>=0?a/b:-ceil_pos(-a,b);}
static I up(I a,I b){return -down(-a,b);}
static Interval iv(I a,I b){Interval v={a,b};return v;}
static I rt(I x){
    I a=(I)__builtin_sqrt((double)x);
    while(a*a>x)--a;
    while((a+1)*(a+1)<=x)++a;
    return a;
}
static I rtup(I x){I a=rt(x);return a+(a*a<x);}
/* Unit of the coordinates is the starting gap g0. For the rate
   comparisons use the common divisor max(g0,1). Its reciprocal is t,
   and h is g0/max(g0,1). The parameter rho ranges from 1/256 to 2. */
static Units units(I rho0,I rho1){
    Units u={mn(S,rho0),mn(S,rho1),mn(S,2*S-rho1),mn(S,2*S-rho0)};
    return u;
}
/* The signed active gap lies in [l,h], its direction in [a,b].
   Bound X, Y, R by monotonicity at integer square-root endpoints. */
static Data data(Units k,I l,I h,I a,I b){
    I u=down(l*(l<0?k.h1:k.h0),S),v=up(h*(h<0?k.h0:k.h1),S);
    I t=4*k.t0*k.t0,w=4*k.t1*k.t1;
    I x0=(u+rt(u*u+t))/2,x1=ceil_pos(v+rtup(v*v+w),2);
    I y0=(-v+rt(v*v+t))/2,y1=ceil_pos(-u+rtup(u*u+w),2);
    I min_u=mx(0,mx(u,-v)),max_u=mx(v,-u);
    Data d={iv(u,v),iv(mx(0,a)*k.h0/S,ceil_pos(mx(0,b)*k.h1,S)),
            iv(x0,x1),iv(y0,y1),iv(rt(min_u*min_u+t),rtup(max_u*max_u+w))};
    return d;
}
/* Bounds for oriented speeds on a fast part of a crossing. */
static Interval fast(Data d){
    if(d.b.h<d.x.l)return iv(0,0);
    I l=0,h=d.b.h+d.y.h;
    if(d.b.l>d.x.h){
        l=mx(d.b.l-d.x.h,mx(d.x.l,d.y.l));
        if(d.x.h)l=mx(l,(ceil_pos(d.b.l,d.x.h)-1)*d.x.l);
        if(d.y.h)l=mx(l,ceil_pos(d.b.l-d.x.h,d.y.h)*d.y.l);
    }
    if(d.x.l>0)h=mn(h,(d.b.h+d.y.h)/d.x.l*d.x.h);
    if(d.y.l>0)h=mn(h,(d.b.h/d.y.l+1)*d.y.h);
    return iv(l*d.r.l/S,ceil_pos(h*d.r.h,S));
}
static I weighted(I r,I v,int upper){
    if(!upper&&v>=INF)v=INF;
    if(upper&&v>=INF)return INF;
    return mn(INF,upper?ceil_pos(r*v,S):r*v/S);
}
static I largeratio(I a,I b,int upper){
    if(b<=0||a>=2049*b)return INF;
    return mn(INF,upper?ceil_pos(a*S,b):a*S/b);
}
/* If P is the first return, Q is the number of opposite falls.
   0 < P*Y-Q*X <= X-beta. Intersect three interval expressions
   using X-Y=u. The first universally strict return ends the search. */
static Interval slow(Data d){
    if(d.b.h<d.u.l)return iv(d.r.l/2,ceil_pos(d.r.h,2));
    I l=INF,h=0;
    int p;
    for(p=1;p<=PMAX;p++){
        I q0=0,q1=0;
        if(!d.x.h||!d.x.l)break;
        q0=mx(0,up(p*d.y.l+d.b.l-d.x.h,d.x.h));
        q1=p*d.y.h/d.x.l;
        if(q1>512||q1-q0>12)break;
        int stop=0;
        for(I q=q0;q<=q1;q++){
            I k=p-q;
            I m=mx(p*d.y.l-q*d.x.h,
              k*(k>=0?d.x.l:d.x.h)-p*d.u.h);
            m=mx(m,k*(k>=0?d.y.l:d.y.h)-q*d.u.h);
            I n=mn(p*d.y.h-q*d.x.l,
              k*(k>=0?d.x.h:d.x.l)-p*d.u.l);
            n=mn(n,k*(k>=0?d.y.h:d.y.l)-q*d.u.l);
            if(m>0&&n<d.x.l-d.b.h)stop=1;
            n=mn(n,d.x.h-d.b.l);
            if(n<=0||m>n)continue;
            I vl=mx(S/2+largeratio(q*d.x.l,n,0),largeratio(p*d.y.l,n,0)-S/2);
            I vh=q?S/2+largeratio(q*d.x.h,m,1):S/2;
            l=mn(l,vl);h=mx(h,vh);
        }
        if(stop){
            if(l>h){++failure;return iv(0,INF);}
            return iv(weighted(d.r.l,l,0),weighted(d.r.h,h,1));
        }
    }
    l=mn(l, mx(S/2,largeratio(p*d.y.l,d.x.h-d.b.l,0)-S/2));
    if(d.b.l>d.u.h)l=mx(l,3*S/2);
    return iv(weighted(d.r.l,l,0),INF);
}
/* Ratios for the front x and the decreasing middle coordinate y.
   No ratio is used when its denominator represents a zero displacement. */
static I ratio(Box v,int frontx,int high){
    if(frontx){
        I a=high?v.x.h:v.x.l;
        I b=high?v.y.l+v.z.l:v.y.h+v.z.h;
        if(high)return !a?0:a>=INF||!b?INF:largeratio(a,b,1);
        return b>=INF?0:!b?INF:largeratio(a,b,0);
    }
    I a=high?v.y.h:v.y.l;
    I b=high?v.z.l:v.z.h;
    if(high)return !a?0:a>=INF?S:ceil_pos(a*S,a+b);
    return !b?S:b>=INF?0:a*S/(a+b);
}
static I possible(Data x,Data y,Data z,int frontx,int high){
    I result=high?0:frontx?INF:S;
    if(x.b.l<=x.x.h&&y.b.l<=y.x.h&&z.b.l<=z.x.h){
        Box v={slow(x),slow(y),slow(z)};
        result=ratio(v,frontx,high);
        ++slow_count;
    }
    if(x.b.h>=x.x.l||y.b.h>=y.x.l||z.b.h>=z.x.l){
        Box v={fast(x),fast(y),fast(z)};
        I value=ratio(v,frontx,high);
        result=high?mx(value,result):mn(value,result);
        ++fast_count;
    }
    return result;
}

/* Cross vertical slices in the monotone x coordinate. The budget left
   is the allowed decrease of y-z. For the upper front, round the cost
   down and the possible travel up. Reverse both for the lower front. */
static I parent_x(Units k,I x,I A,I B,I g,I h,int upper,I step){
    I left=h;
    for(int count=0;count<8192&&left>0;count++){
        if(x>4*S)return x;
        I X=x+step;
        I a=A-h,b=mn(B,X),c=A-g,d=mn(B-g+h,b);
        I v=0;
        if(a<=b&&c<=d)v=possible(
            data(k,x,X,g-h,g),
            data(k,-b,-a,mx(x-d,g-h),X-c),
            data(k,c,d,x-b,X-a),1,upper);
        else if(!upper)v=INF;
        if(!v)return x;
        if(upper){
            if(v>=INF){x+=step;continue;}
            if(v*left<=step*S)return x+ceil_pos(v*left,S);
            left-=step*S/v;
        }else{
            if(v*left<=step*S)return x+v*left/S;
            left-=ceil_pos(step*S,v);
        }
        x+=step;
    }
    return left>0&&upper?5*S:x;
}
/* Bound the drop in y in the strip where y is no larger than the
   previous lower bound (lower=1) or close to the upper bound. */
static I parent_y(Units k,I y,I L,I H,I g,I h,int lower){
    I a=y-h,b=mn(y,H),c=y-g-(lower?0:h),d=mn(y-g+h,b);
    L=mx(L,a);
    I v=lower?S:0;
    if(a<=b&&c<=d&&L<=H)v=possible(
        data(k,L,H,g-h,g),
        data(k,-b,-a,mx(L-d,g-h),H-c),
        data(k,c,d,L-b,H-a),0,lower);
    return y-(lower?ceil_pos(h*v,S):h*v/S);
}
/* Ten times the contact energy, in units of S^2. */
static I contact(I a,I b){
    return 20*a*a+10*b*b-7*mx(a,0)*mn(mx(a,0),mx(-b,0));
}
static I minimum(I a,I b){
    if(23*a<=10*S&&10*S<=23*b)return 130*S*(I)S/23;
    return mn(contact(a,a-S),contact(b,b-S));
}
static I maximum(I L,I H,I a,I b){
    return mx(mx(contact(-a,-L),contact(-a,-H)),mx(contact(-b,-L),contact(-b,-H)));
}
static int prove(I alpha,I omega,I rho,I sigma,int steps){
    Units k=units(rho,sigma);
    I L=alpha,H=omega,A=alpha,B=omega;
    I h=S/steps,g=S;
    I original=minimum(alpha,omega);
    for(int j=0;j<steps;j++,g-=h){
        I l=parent_x(k,L,A,B,g,h,0,h);
        I r=parent_x(k,H,A,B,g,h,1,h);
        if(r>4*S||l>4*S)return 0;
        I a=parent_y(k,A,L,r,g,h,1);
        I b=parent_y(k,B,L,r,g,h,0);
        L=mx(l,a);H=r;A=a;B=mn(b,r);
        if(L>H||A>B){
            ++failure;
            if(failure==1)printf("Inverted box\n");
            return 0;
        }
    }
    I bound=maximum(L,H,A,B);
    if(bound>=original)return 0;
    if(!least_gap||least_gap>original-bound)least_gap=original-bound;
    return 1;
}

static I tested[13],passed[13];
static int depth_max;
static I unmet;
static void cover(I a,I b,I r,I s,int d){
    ++tested[d];
    if(d>depth_max)depth_max=d;
    int N=32<<mx(0,d-2);
    if(prove(a,b,r,s,N)){++passed[d];return;}
    if(d>=9){
        ++unmet;
        if(unmet<=50)printf("unmet %lld %lld %lld %lld\n",a,b,r,s);
        return;
    }
    I m=(a+b)/2,u=(r+s)/2;
    cover(a,m,r,u,d+1);cover(m,b,r,u,d+1);
    cover(a,m,u,s,d+1);cover(m,b,u,s,d+1);
}
int main(void){
   for(int a=-32;a<8;++a){
       for(int r=0;r<16;++r)
           cover(a*(S/8),(a+1)*(S/8),mx(S/256,r*(S/8)),(r+1)*(S/8),0);

   }
   for(int d=0;d<=depth_max;d++)
       printf("level %d checked %lld passed %lld\n",d,tested[d],passed[d]);
   printf("fast %lld slow %lld unmet %lld inverted %lld\n",fast_count,slow_count,unmet,failure);
   printf("least scaled margin %lld\n",least_gap);
   return failure||unmet;
}
