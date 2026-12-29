# Die Fixpunktdichte von A382822 mit elementaren Mitteln

Für die [OEIS-Folge A382822](https://oeis.org/A382822) gilt der folgende Grenzwert über alle reellen oberen Grenzen.

$$
\boxed{\displaystyle
\lim_{X\to\infty}
\frac{\sqrt{6\pi\log_2 X}}{X}
\#\{i\in\mathbb N:1\le i\le X,\ a(i)=i\}=1.}
$$

Dieser Beweis verwendet die Blockstruktur sowie die exakte Identität mit [A098482](https://oeis.org/A098482). Die lokale Abschätzung folgt hier aus der Pflasterungsrekursion und der Wallis-Formel. Schon [Stolarsky und Schmid](../SOURCES.md#binary-digit-sums) untersuchten die zugrunde liegenden Ziffernsummen. Schmids Satz 1.2 liefert zusammen mit dem Fixpunktkriterium einen weiteren Weg zum Hauptterm. Jeder Schritt einschließlich der Übertragung von Zweierpotenzen auf beliebige reelle Grenzen wurde in Lean 4.33.1 formal geprüft.

## 1. Zufällige Schritte und die Anzahl ausgeglichener Pflasterungen

Schreibe $T_n(k)$ für die Anzahl der Pflasterungen eines Streifens der Länge $n$ durch Einheitsquadrate und rote oder blaue Dominosteine der Länge 2, bei denen die Anzahl roter Steine minus der Anzahl blauer Steine gleich $k$ ist. Es sei $B_n=T_n(0)$.

Ein Zufallsweg starte bei 0 und mache unabhängig Schritte der Länge 1 oder 2 mit je Wahrscheinlichkeit $1/2$. Für eine Funktion $f$ bezeichne $L_n(f)$ den nach den Wahrscheinlichkeiten gewichteten Wert von $f(d)$ über alle Wege, die $n$ genau treffen. Dabei zählt $d$ die Zweierschritte. Wege, die $n$ überspringen, tragen null bei. Nach dem ersten Schritt gilt

$$
L_0(f)=f(0),\qquad L_1(f)=f(0)/2,\qquad
L_{n+2}(f)=\tfrac12\big(L_{n+1}(f)+L_n(d\mapsto f(d+1))\big).
$$

Färbt man jeden Zweierschritt unabhängig mit je gleicher Wahrscheinlichkeit rot oder blau, so hat jede einzelne gefärbte Pflasterung der Länge $n$ die Wahrscheinlichkeit $2^{-n}$. Ein Einheitsquadrat kostet einen Faktor $1/2$, jeder gefärbte Dominostein zwei solche Faktoren. Mit

$$
q_{2j}=\binom{2j}{j}4^{-j},\qquad q_{2j+1}=0
$$

folgt deshalb

$$
L_n(d\mapsto q_d)=B_n/2^n.
$$

Wir benötigen drei elementare Abschätzungen.

* Die Gesamtmasse $L_n(1)=2/3+(-1/2)^n/3$ ist höchstens 1. Die Formel folgt sofort aus der Rekursion.
* Für $D_n=L_n(d\mapsto(-1)^d)$ gilt $D_{n+2}=(D_{n+1}-D_n)/2$ und damit $D_{n+3}=-(D_{n+1}+D_n)/4$. Die ersten Werte und Induktion liefern $|D_n|\le(9/10)^n$. Daher geht die Gesamtmasse der Wege mit geradem $d$ gegen $1/3$.
* Für jeden reellen Parameter $t$ gilt $L_n(d\mapsto(n-3d+t)^2)\le t^2+n$. Bei $n=0,1$ ist das direkt zu prüfen. Beim Übergang zu $n+2$ braucht man an den vorherigen Stellen die Parameter $t+1$ und $t-1$. Das Mittel der beiden Schranken ist $t^2+n+3/2\le t^2+n+2$.

## 2. Die Wallis-Abschätzung

Für gerades $d=2j$ setze $x=\sqrt{\pi/6}\,q_d$. Das endliche Wallis-Produkt

$$
W_j=\prod_{i=0}^{j-1}\frac{2i+2}{2i+1}\frac{2i+2}{2i+3}
$$

erfüllt $W_j(2j+1)q_d^2=1$ durch Kürzen der Fakultäten. Die in Mathlib bewiesenen Wallis-Schranken sind

$$
\frac{2j+1}{2j+2}\frac{\pi}{2}\le W_j\le\frac{\pi}{2}.
$$

Damit folgt

$$
\frac1{3(d+1)}\le x^2\le\frac{d+2}{3(d+1)^2},
\qquad 0<x\le1,\qquad 3dx^2\le1\le(3d+3)x^2.
$$

Setze $s=\sqrt n$ für $n\ge1$ und $v=|n-3d|+3$. Die letzten Ungleichungen liefern $|(sx)^2-1|\le x^2v$. Nach Division durch $sx+1$ gilt $s|sx-1|\le xv$. Wegen $x\le1$ folgt auch $s^2x\le s+v$. Insgesamt erhalten wir

$$
s^3|sx-1|\le(s+v)v\le32\big(n+(n-3d)^2\big).
$$

Die letzte Schranke folgt aus $2sv\le s^2+v^2$, $v^2\le2(n-3d)^2+18$ und $s^2\ge1$. Für ungerades $d$ sind sowohl $q_d$ als auch der Indikator für gerade $d$ gleich null. Anwenden von $L_n$ und der Schranke für das zweite Moment bei $t=0$ ergibt

$$
\left|\sqrt{\frac{\pi n}{6}}\,\frac{B_n}{2^n}
-L_n(d\mapsto[d\ {\rm gerade}])\right|\le \frac{64}{\sqrt n}.
$$

Folglich konvergiert $\sqrt{\pi n/6}\,B_n/2^n$ gegen $1/3$.

## 3. Zweierpotenzen und feste Farbunterschiede

Für eine Zahlenfolge $f$ bezeichnen wir den normierten Wert $\sqrt{\pi n/6}\,f(n)/2^n$ mit $M_n(f)$. Ist $M_n(f)\to c$, dann liefert Verschieben um eine Stelle $M_n(f(\,\cdot+1))\to2c$. Dies folgt aus $\sqrt{(n+1)/n}\to1$.

Aus der Identität für die Anzahl $F(X)$ der Fixpunkte bis einschließlich $X$,

$$
2F(2^n-1)=B_{n-1}+2B_{n-2}+5,\qquad n\ge3,
$$

folgt $M_n(m\mapsto F(2^m-1))\to1/6$.

Die gleiche Methode zeigt für jeden festen ganzzahligen Farbunterschied $k$

$$
\sqrt{\pi n/6}\,T_n(k)/2^n\longrightarrow1/3.
$$

Denn $T_n(-k)=T_n(k)$ und die Rekursion nach dem letzten Teil lautet $T_{n+2}(k)=T_{n+1}(k)+T_n(k-1)+T_n(k+1)$. Bei $k=0$ liefert sie zunächst den Grenzwert für $k=1$, danach durch Induktion alle übrigen.

## 4. Feste Binärpräfixe

Sei $v\ge0$ ein fester ganzzahliger Wert. Betrachte alle Zahlen $p\in[v2^n,(v+1)2^n)$, also alle Fortsetzungen des Binärpräfixes $v$ um $n$ freie Bits. Für $w(p)$, die Zahl der binären Einsen, setze $D(p)=w(p)-w(\lfloor p/3\rfloor)$. Mit $U_n(j,r)$ zählen wir die Fortsetzungen mit $p\bmod3=j$ und $D(p)=r$.

Beim Anhängen eines Bits $b$ wechselt der Divisionsrest $j$ zu $j'=(2j+b)\bmod3$ und $D$ ändert sich um $b-\lfloor(2j+b)/3\rfloor$. Daraus folgen

$$
\begin{aligned}
U_{n+1}(0,r)&=U_n(0,r)+U_n(1,r),\\
U_{n+1}(2,r)&=U_n(2,r)+U_n(1,r),\\
U_{n+1}(1,r)&=U_n(0,r-1)+U_n(2,r+1).
\end{aligned}
$$

Für festes $r$ ergibt sich aus diesen Übergängen

$$
U_{n+1}(1,r)=
\begin{cases}
T_n(r-D(v)-1), & v\equiv0\pmod3,\\
T_{n+1}(r-D(v))-T_n(r-D(v)), & v\equiv1\pmod3,\\
T_n(r-D(v)+1), & v\equiv2\pmod3 .
\end{cases}
$$

Für $n=0,1$ erhält man dies direkt aus dem einzigen Anfangswert $v$. Für höhere $n$ erfüllt die linke Seite dieselbe Rekursion wie die rechte. Dazu setzt man in der dritten Übergangsgleichung die beiden ersten ein. Nach Abschnitt 3 hat die Folge mit Gliedern $U_{n+1}(1,r)$ in der Normierung $M_n$ stets Grenzwert $1/3$.

Wir verwenden nun zweimal dieselbe Beobachtung. Seien $f_u,g_u$ nichtnegative Folgen mit $f_u(n+1)=f_{u+1}(n)+g_u(n)$ und $\liminf M_n(g_u)\ge c$ für jeden festen Parameter $u\ge0$. Dann ist $\liminf M_n(f_u)\ge c$. Tatsächlich gilt nach $l$ Schritten zunächst die untere Schranke $c(1-2^{-l})$. Jeder neue Schritt halbiert den noch fehlenden Betrag. Gleichmäßigkeit in $u$ wird dabei nicht benötigt.

Die beiden ersten Übergangsgleichungen liefern damit für $j=0,2$ die untere Schranke $1/3$ für den normierten unteren Grenzwert von $U_{n+1}(j,r)$. Man setzt hierfür $f_u(n)=U_{n+1}(j,r)$ und $g_u(n)=U_{n+1}(1,r)$ unabhängig von $u$. Für $U_n(j,r)$ ergibt sich wegen der Indexverschiebung die untere Schranke $1/6$.

## 5. Aus der unteren Schranke wird der exakte Grenzwert

Sei $H_u(n)$ die Anzahl der $p\in[v2^n,(v+1)2^n)$, für die $2^{u+1}p$ ein positiver Fixpunkt ist. Ein positiver gerader Wert $e$ ist genau dann Fixpunkt, wenn $3\nmid e$ und $D(e)+\nu_2(e)=2$. Unterscheiden wir bei den $n+1$ freien Bits das letzte Bit, so folgt

$$
H_u(n+1)=H_{u+1}(n)+
U_n(0,-\lfloor u/2\rfloor)+
U_n(2,2-\lfloor (u+1)/2\rfloor).
$$

Für das letzte Bit 0 ist dies unmittelbar. Für das letzte Bit 1 wird danach $u+1$ Mal eine Null angehängt. Der Rest wechselt bei diesen Nullen zwischen 1 und 2. Beim Rest 2 sinkt $D$ um eins, beim Rest 1 bleibt es gleich. Das ergibt die beiden angegebenen Verschiebungen.

Die beiden letzten Summanden haben zusammen einen normierten unteren Grenzwert von mindestens $1/3$. Die Beobachtung aus Abschnitt 4 liefert $\liminf M_n(H_0)\ge1/3$. Die geraden Fixpunkte im Intervall $[v2^{n+1},(v+1)2^{n+1})$ werden genau von $H_0(n)$ gezählt. Folglich hat die Anzahl aller Fixpunkte in $[v2^n,(v+1)2^n)$ einen normierten unteren Grenzwert von mindestens $1/6$.

Für jede feste Zahl $v$ wähle $L$ mit $2^L>v$. Die $2^L$ aufeinanderfolgenden Intervalle dieser Breite ab 0 zerlegen $[0,2^{n+L})$. Der normierte Grenzwert der Gesamtzahl ist nach Abschnitt 3 genau $2^L/6$. Weil jedes Teilintervall bereits den unteren Grenzwert $1/6$ erreicht oder übertrifft, hat jedes auch oberen Grenzwert höchstens $1/6$. Für jedes feste $v\ge1$ folgt durch Addition

$$
\sqrt{\pi n/6}\,\frac{F(v2^n-1)}{2^n}\longrightarrow\frac v6.
$$

## 6. Alle oberen Grenzen

Wähle eine beliebig große feste ganze Zahl $P$. Für jedes hinreichend große ganzzahlige $X$ wähle $n$ mit $P2^n\le X<P2^{n+1}$ und $v=\lfloor X/2^n\rfloor$. Dann $P\le v<2P$, $v2^n\le X<(v+1)2^n$ und $n\le\log_2 X\le n+v+1$. Insbesondere

$$
\frac{F(v2^n-1)\sqrt{6\pi n}}{(v+1)2^n}
\le\frac{F(X)\sqrt{6\pi\log_2 X}}{X}
\le\frac{F((v+1)2^n-1)\sqrt{6\pi(n+v+1)}}{v2^n}.
$$

Die äußeren Ausdrücke konvergieren für festes $v$ gegen $v/(v+1)$ und $(v+1)/v$. Da nur endlich viele Präfixe vorkommen, gelten die Abschätzungen ab einem gemeinsamen Schwellenwert. Für beliebig große $P$ nähern sich beide Schranken der 1. Das beweist die Behauptung für alle ganzzahligen Grenzen. Für reelle $X$ folgt sie durch Einengen zwischen $\lfloor X\rfloor$ und $\lfloor X\rfloor+1$.

## Formale Prüfung

Der Schlusssatz A382822.Density.fixed_point_asymptotic verwendet direkt die Kardinalität der positiven ganzen Indizes $i$ von 1 bis $\lfloor X\rfloor$ mit $\operatorname{oeis}(i)=i$. Der Logarithmus steht als Real.logb 2 im Satz. Die Beschränkung auf positive Indizes schließt den außerhalb der OEIS definierten Hilfswert 0 aus.

Die Prüfreihenfolge nach A382822.lean, A382822Blocks.lean und A382822Domino.lean ist A382822Walk.lean, A382822Wallis.lean, A382822Scale.lean, A382822Dyadic.lean, A382822Prefix.lean, A382822Interval.lean und A382822Limit.lean. Die beiden Module Dyadic und Prefix sind voneinander unabhängig. Alle geprüften Hauptsätze verwenden höchstens propext, Classical.choice und Quot.sound.

Die vorliegende Formalisierung umfasst den Hauptterm für alle reellen Grenzen.
