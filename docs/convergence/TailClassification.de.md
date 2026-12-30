# Die acht möglichen Endverläufe bei A372983

Für beliebige nichtnegative ganze Startwerte $`f(1), f(2), f(3)`$ betrachte die [Rekursion aus OEIS A372983](https://oeis.org/A372983)

```math
 f(n)=\left\lfloor \frac{n+f(n-1)+f(n-2)}{1+f(n-3)}\right\rfloor,\qquad n\ge4 .
```

Zwei Folgen haben denselben Endverlauf, wenn sie von einem Index an in jedem späteren Wert übereinstimmen.

**Klassifikationssatz.** Unter allen Folgen mit $`f(n)=\sqrt n+O(1)`$ treten genau acht Endverläufe auf. Repräsentanten sind die Folgen mit den Startwerten

```math
 (1,1,1),\ (1,1,5),\ (1,1,2),\ (1,1,11),\
 (1,5,5),\ (1,7,8),\ (1,2,8),\ (4,4,5).
```

Die Konstante in $`O(1)`$ darf von den Startwerten abhängen. Für alle $`n\ge108`$, ab denen die Folge in einem dieser Endverläufe liegt, gilt

```math
 \lfloor\sqrt n\rfloor-2\le f(n)\le\lfloor\sqrt n\rfloor+4.
```

Für kleinere $`n`$ kann das scheitern. Die Folge mit den Startwerten $`(1,1,11)`$ hat $`f(104)=7`$ und $`f(107)=15`$. Die Verteilung der Abweichungen ist dann eine der vier in [InitialValues.md](../InitialValues.md#2-a-class-with-eight-tails) bestimmten Grenzverteilungen.

**Folgerung.** Für ein beliebiges Starttripel sind die folgenden Aussagen äquivalent.

1. $`f(n)/\sqrt n\to1`$.
2. $`f(n)=\sqrt n+O(1)`$.
3. Es tritt einer der acht Endverläufe ein.
4. $`\liminf_{n\to\infty}\sum_{j=1}^6 f(n-j)/\sqrt n<6{,}001`$.
5. Die Folge der Quotienten $`f(n)/\sqrt n`$ konvergiert auf jeder Restklasse modulo 6.

Die Äquivalenz von 1, 2 und 4 folgt aus [Bounded.de.md](Bounded.de.md) und dessen Vorarbeiten. Der Übergang von 5 zu 1 folgt aus [Rotation.de.md](Rotation.de.md). Die Folgerungen von 1 auf 5 sowie von 3 auf 2 sind unmittelbar. Der neue Beweis für 2 nach 3 folgt unten. Er benötigt die Argumente für die anderen Richtungen nicht.

Falls ein weiterer Endverlauf existiert, hat mindestens eine Restklasse ein ganzes Intervall positiver Länge von Häufungswerten der Quotienten. Tatsächlich hat jede dieser Teilfolgen wegen der in Lean bewiesenen Quadratwurzelordnung positive, endliche untere und obere Grenzwerte. Nach der unten verwendeten Produktformel ist $`f(n+6)-f(n)=O(1)`$ auch ohne Voraussetzung 2, wie in [Basin.de.md](Basin.de.md) erläutert. Die Differenzen benachbarter Quotienten in der Teilfolge streben damit gegen null. Jeder Wert zwischen ihrem unteren und oberen Grenzwert wird beliebig genau erreicht.

**Reichweite.** Ob es ein Starttripel außerhalb dieser fünf äquivalenten Bedingungen überhaupt gibt, entscheidet diese Datei allein nicht. Nach [Convergence.de.md](Convergence.de.md) gibt es keines, also hat jede Folge der Rekursion einen der acht Endverläufe. Für positive Startwerte $`x,y,z`$ mit $`\min(x,z)\le y\le xz`$ gilt bereits der unbedingte, in Lean geprüfte Satz aus [InitialValues.md](../InitialValues.md#2-a-class-with-eight-tails). Dort stimmen zwei Folgen mit gleichem Endverlauf ab dem einheitlichen Index 551 überein. Für die Gesamtheit aller Anfangstripel sind die Quadratwurzelgrenzen mit gemeinsamer Einsatzschwelle nach dem dortigen Gegenbeispiel unmöglich. Der Beweis dieses Zusatzsatzes ist ein Papierbeweis mit zwei endlichen Ganzzahlprüfungen in Python und C.

## 1. Die sechs Speicherplätze

Setze $`b_i=f(i)+1`$. Es gilt

```math
 b_t=1+\left\lfloor\frac{t-2+b_{t-1}+b_{t-2}}{b_{t-3}}\right\rfloor,\qquad
 b_i b_{i+3}=i+1+b_{i+1}+b_{i+2}+r_i,\quad 1\le r_i\le b_i . \tag{1}
```

Im ganzen folgenden Beweis sei $`b_t=\sqrt t+O(1)`$. Wir betrachten nur hinreichend große Indizes. Sechs Plätze $`w_0,\ldots,w_5`$ enthalten die letzten Werte ihrer Restklassen modulo 6 und heißen der Reihe nach

```math
 (A,c,B,a,C,b).
```

Der Kleinbuchstabe $`b`$ ohne Index bezeichnet den sechsten Platz. Gegenüberliegende Plätze gehören zusammen. Wir verwenden ihre Differenzen $`D_A=A-a,\ D_B=B-b,\ D_C=C-c`$, ihre Summen $`S_i`$ und ihre Produkte $`P_i`$ für $`i=A,B,C`$. Die Bezeichnung ist nach jeder zyklischen Drehung der sechs Plätze neu möglich. Die Nummer des ersten Platzes in der ursprünglichen Reihenfolge merken wir uns dann als $`\theta\bmod6`$.

Nach (1) gilt

```math
 b_{i+3}(b_{i+6}-b_i)
  =3+b_{i+4}+b_{i+5}-b_{i+1}-b_{i+2}+r_{i+3}-r_i.
```

Die rechte Seite ist betragsmäßig höchstens $`\sqrt i+O(1)`$. Jede Änderung eines Platzes ist deshalb schließlich $`-1,0`$ oder $`1`$. Ein Abfall erfordert einen Anstieg der Gegenposition drei Stellen zuvor. Bei nicht größerem Nenner hätte der Zähler um mindestens 4 zugenommen. Nach einem Anstieg ist ein Anstieg der Gegenposition drei Stellen später unmöglich. Bei Erhöhung des Nenners um eins müsste der Zähler dazu um mehr als den bisherigen Gegenwert zunehmen, wächst aber um höchstens 8.

Wir verbuchen einen späteren Abfall bereits beim auslösenden Anstieg. Die zwei Zwischenrechnungen benötigen den betroffenen Platz nicht. Wenn die eigentliche Aktualisierung des Platzes ansteht, ändert sich der verbuchte Wert daher nicht mehr. Es bleiben zwei Arten von Ereignissen.

* Ein einzelner Anstieg erhöht eine Paarsumme um eins.
* Ein gekoppelter Anstieg und Abfall ändert die Differenz um zwei und bewahrt die Paarsumme.

Die verbuchten Werte sind weiterhin $`\sqrt t+O(1)`$. Das verbuchte Produkt jedes Paares unmittelbar vor $`t`$ entspricht einer Anwendung von (1) höchstens sechs Stellen entfernt. Bei einem vorgezogenen Abfall verwendet man diejenige Berechnung, bei der der Abfall tatsächlich stattfindet. Also

```math
 P_i=t+2\sqrt t+r+O(1),\quad 1\le r\le\sqrt t+O(1),\qquad
 S_i=\sqrt{D_i^2+4P_i}=2\sqrt t+2+\frac{r}{\sqrt t}+O(t^{-1/2}). \tag{2}
```

## 2. Gleichzeitige Grenzen für alle drei Paare

Setze

```math
 n_s=\left\lfloor\frac{(2s-5)^2}{16}\right\rfloor,\qquad
 c_s=s^2/4-s+2 .
```

Es gilt $`2\sqrt{n_s}+2=s-\tfrac12+O(1/s)`$. Nach (2) muss daher unmittelbar vor $`n_s`$ jede der drei ganzzahligen Paarsummen genau $`s`$ betragen. Wir nennen $`[n_s,n_{s+1})`$ eine Phase. In jeder genügend späten Phase hat jedes Paar genau einen einzelnen Anstieg.

Ein Anstieg eines Platzes $`j`$ zur Zeit $`t`$ wird genau dann ausgelöst, wenn

```math
 t\ \ge\ N_j=w_jw_{j+3}-w_{j-1}-w_{j-2}+2,\quad
 t\equiv j+\theta\pmod6 . \tag{3}
```

Platzindizes werden modulo 6 gelesen. Die beiden vorausgehenden Plätze sind in diesem Augenblick die tatsächlichen Nachbarwerte. Ist für $`j`$ schon ein Abfall vorgezogen, so ist der Test gegen den kleineren verbuchten Wert ebenfalls falsch, denn die Rechnung wird genau diesen Wert liefern. Die Bedingung (3) folgt dann wieder aus (1).

Solange die Summe eines Paares $`s`$ ist, gilt $`N_j=c_s+O(1)`$. Bei Summe $`s+1`$ gilt $`N_j=c_{s+1}+O(1)`$, und dies liegt um eine mit $`s`$ wachsende Distanz nach dem Ende der Phase. Somit gibt es in einem Paar nach dem einzelnen Anstieg kein weiteres Ereignis dieser Phase. Wir nennen es dann abgeschlossen. Alle Ereignisse liegen bei $`c_s+O(1)`$. Für die obere Schranke genügt es, dass nach Überschreiten sämtlicher möglicher Schwellen jedes noch nicht abgeschlossene Paar bei jeder Gelegenheit einen Anstieg haben müsste. Nach einem Anstieg ist die Gegenposition aber drei Stellen lang bis einschließlich ihrer Berechnung für einen Anstieg gesperrt. Insbesondere liegen keine vorgezogenen Abfälle an den Phasengrenzen.

### Der exakte Übergang

Ein Anfangszustand mit Summen $`s`$ ist durch $`D=(D_A,D_B,D_C)`$ bestimmt. Die Plätze sind

```math
 w=\frac12(s+D_A,s-D_C,s+D_B,s-D_A,s+D_C,s-D_B).
```

Für jedes noch nicht abgeschlossene Paar berechnen wir für beide Plätze die erste Zeit gemäß (3), die strikt nach dem letzten Ereignis liegt. Beim ersten Ereignis entfällt die letzte Einschränkung, da alle Schwellen weit hinter $`n_s`$ liegen. Die kleinste Zeit gewinnt. Zwischen zwei Ereignissen bleiben alle verbuchten Werte gleich. Folglich gibt die Vorschrift genau den nächsten Anstieg.

Steigt $`X=w_j`$ an, heiße $`Y=w_{j+3}`$ der alte Partner. Die zwei tatsächlich folgenden Werte $`y_1,y_2`$ kann man mit (3) bereits bestimmen, indem man zuerst $`X`$ erhöht und dann die Plätze $`j+1,j+2`$ in dieser Reihenfolge auf einen eigenen Anstieg prüft. Abgeschlossene Plätze bleiben unverändert. Vorgezogene Abfälle der beiden Folgeplätze sind bereits enthalten. Ein neu durch einen dieser beiden Schritte ausgelöster Abfall betrifft keinen der beiden benötigten Folgewerte. Nach (1) fällt der Partner genau dann ab, wenn

```math
 t+1+y_1+y_2<(X+1)(Y-1). \tag{4}
```

Im anderen Fall schließt der Anstieg das Paar ab.

Ersetzt man $`s`$ durch $`s+12k`$, so wächst jeder Platz um $`h=6k`$. Alle noch relevanten Schwellen in (3) und die Vergleichszeit in (4) wachsen um genau

```math
 h(s-2)+h^2 .
```

Denn auch die beiden Faktoren auf der rechten Seite von (4) haben Summe $`s`$. Die Zeitverschiebung ist durch sechs teilbar. Damit hängt der Übergang $`D\mapsto D'`$ nur von $`s\bmod12`$, $`D`$ und der gewählten Drehung ab. Die Reduktion von $`s`$ darf rechnerisch negative Plätze erzeugen. Die Rechnungen benutzen nur die durch die Verschiebung unveränderten Vergleiche.

Die Folge der Zustände $`(s\bmod12,D)`$ ist wegen $`D=O(1)`$ endlichwertig, und der Übergang ist deterministisch. Sie wird also periodisch. Es genügt, alle möglichen Zyklen zu bestimmen.

## 3. Richtungen und Größe möglicher Veränderungen

Schreibe

```math
 \beta_A=D_C-D_B,\qquad \beta_B=D_A-D_C,\qquad \beta_C=D_B-D_A .
```

Ein positiver Anstieg im Paar $`A,a`$ bedeutet hier einen Anstieg von $`A`$, ein negativer einen Anstieg von $`a`$. Bei negativem Anstieg sind in den folgenden Regeln $`D_A,\beta_A`$ durch $`-D_A,-\beta_A`$ zu ersetzen. Für die anderen Paare gelten zyklisch dieselben Regeln.

Für einen positiven Anstieg gelten die notwendigen Bedingungen

```math
 \begin{array}{ll}
 \text{jeder Anstieg}&\beta_A\ge-2,\\
 \text{einzelner Anstieg}&D_A\ge-8,\\
 \text{gekoppelter Anstieg}&\beta_A\ge D_A+5 .
 \end{array} \tag{5}
```

Tatsächlich ist das bisherige Produkt $`P=Aa`$ nach der Rechnung an $`t-3`$ strikt größer als $`t-5+c+B`$, denn etwaige inzwischen vorgezogene Abfälle verkleinern die beiden verbuchten Werte nur. Wegen des Anstiegs ist $`P\le t-2+C+b`$. Daraus folgt $`\beta_A>-3`$. Für einen einzelnen Anstieg mit altem $`X=A,Y=a`$ gilt

```math
 XY>t-5+b_{t-5}+b_{t-4},\qquad
 (X+1)(Y-1)\le t+1+b_{t+1}+b_{t+2}.
```

Die beiden Nachbarwerte wachsen jeweils höchstens um eins, also $`Y-X<9`$. Bei einem gekoppelten Anstieg liefert (4)

```math
 P-D_A-1>t+1+y_1+y_2\ge t+1+c+B.
```

Zusammen mit der oberen Schranke für $`P`$ ergibt das die letzte Bedingung von (5).

### Eine einseitige Schranke für die Quadrate

Sei $`M\ge1`$ eine obere Schranke für alle $`|D_i|`$ in einem beliebigen Stück einer Phase, einschließlich beider Randzustände. Für jedes einzelne Paar gilt darin

```math
 D_i(\text{Ende})^2-D_i(\text{Anfang})^2\le10M. \tag{6}
```

Wenn gekoppelte Ereignisse des Paares vorkommen, seien $`t_1,t_2`$ die Zeiten des ersten und letzten. Die Summe des Paares bleibt bis einschließlich dieser gekoppelten Ereignisse $`s`$. Die beiden benachbarten Plätze kommen aus den zwei anderen Paaren mit Summen $`s`$ oder $`s+1`$. Ihre Summe liegt zwischen $`s-M`$ und $`s+1+M`$. Nach (3) ist das Produkt vor dem ersten Ereignis höchstens $`t_1-2+s+1+M`$. Nach (4) ist es nach dem letzten strikt größer als $`t_2+1+s-M`$, wobei die folgenden Werte mindestens so groß sind wie die bereits verbuchten Werte. Der Produktrückgang ist demnach kleiner als $`2M-2`$. Da die Summe sich nicht ändert, wächst das Quadrat der Differenz höchstens um $`8M-12`$. Ein möglicher einzelner Anstieg erhöht das Quadrat um höchstens $`2M+1`$. Damit folgt (6), auch wenn nur der einzelne Anstieg vorkommt.

Beginnt der Rest einer Phase mit $`H=\max|D_i|\ge13`$, so ist sein tatsächliches Maximum $`M`$ wegen $`M^2\le H^2+10M`$ höchstens $`H+6`$. Die Größe

```math
 Q=D_A^2+D_B^2+D_C^2
```

kann auf dem Rest einer Phase also um höchstens $`30(H+6)`$ wachsen.

## 4. Ein Zyklus hat einen kleinen Zustand

Wähle auf einem Zyklus eine Phasengrenze mit minimalem $`Q`$. Setze $`G=\max|D_i|`$ an dieser Grenze. Wir zeigen $`G<220`$. Nehmen wir dazu $`G\ge220`$ an. Drehe die Plätze so, dass anfangs $`D_A=G`$.

Betrachte die folgenden zwei Phasen einschließlich aller Zwischenzustände und nenne das Maximum der Beträge $`M`$. Aus (6) folgt

```math
 M^2\le G^2+20M,\qquad M\le G+11 .
```

Zu jeder Zeit innerhalb der ersten $`r`$ Phasen, $`r=1,2`$, kann ein einzelnes Quadrat gegenüber dem Anfang um höchstens $`30rM`$ abgefallen sein. Denn am Ende der $`r`$ Phasen ist $`Q`$ mindestens so groß wie anfangs. Die beiden anderen Quadrate können zusammen um höchstens $`20rM`$ gewachsen sein. Das betrachtete Quadrat kann vom genannten Zeitpunkt bis zum Ende um höchstens $`10rM`$ wachsen. Insbesondere

```math
 D_A\ge G-17\ \text{in der ersten Phase},\qquad
 D_A\ge G-35\ \text{in beiden Phasen}. \tag{7}
```

Dies folgt durch Quadrieren der rechten Schranken und Einsetzen von $`M\le G+11,\ G\ge220`$. Das Vorzeichen bleibt positiv, weil die Differenzen um höchstens zwei springen.

In der ersten Phase schwankt jedes einzelne Quadrat um höchstens $`40M`$, denn es liegt zwischen dem Anfangswert minus $`30M`$ und dem Anfangswert plus $`10M`$. Wird zu irgendeiner Zeit der zwei Phasen ein Wert $`T`$ erreicht, so liegt das zugehörige Quadrat in der gesamten ersten Phase bei mindestens $`T^2-50M`$. Bei einem späteren Auftreten von $`T`$ ist der Anfangswert des Quadrats nämlich mindestens $`T^2-20M`$.

### 4.1. Ein durchgehend großer Richtungsvorteil

Wir benötigen eine Hilfsaussage. Gilt in einer ganzen Phase $`\beta_i\ge27`$, so ist $`D_i\ge3`$ am Ende. Entsprechend ergibt $`\beta_i\le-27`$ den Endwert $`D_i\le-3`$.

Beweise die erste Richtung. Nach (5) kommen nur positive Ereignisse vor. Die Differenz wächst jeweils um zwei, beim abschließenden einzelnen Anstieg um eins. Bezeichne die Differenz unmittelbar vor dem einzelnen Anstieg mit $`d`$ und dessen Zeit mit $`t`$. Es gilt $`d\ge-8`$. Vor jedem Anstieg mit Differenz $`e`$ liegt die Schwelle (3) höchstens bei

```math
 c_s-e^2/4-27/2,
```

denn die Summe der beiden vorausgehenden Plätze ist mindestens $`s+\beta_i/2`$. Der Anstieg erfolgt spätestens sechs Stellen nach dieser Schranke oder sechs Stellen nach dem vorangehenden Anstieg desselben Paares, je nachdem, was später liegt. Andernfalls hätte bereits der vorige Besuch desselben Platzes einen Anstieg ausgelöst. Für den ersten Anstieg liegt die Phasengrenze weit vor allen Schwellen. Rückwärts eingesetzt ergibt sich

```math
 t\le c_s-27/2+6+\max_{j\in\mathbb Z_{\ge0}}
                 \bigl(-(d-2j)^2/4+6j\bigr)
   \le c_s-27/2+15+3d .
```

Die letzte Abschätzung folgt durch quadratische Ergänzung. Dagegen ist die Summe der beiden Folgewerte höchstens $`s+1-27/2`$, weil sie unmittelbar vor $`t+3`$ die beiden gerade aktualisierten Plätze sind und der Richtungsvorteil weiter gilt. Nach (4) liefert der unveränderte Partner deshalb

```math
 t\ge c_s+27/2-d^2/4-d-5 .
```

Zusammen wäre $`27\le d^2/4+4d+20`$. Für $`-8\le d\le1`$ ist das unmöglich. Daher ist der Endwert $`d+1\ge3`$. Die zweite Richtung folgt durch Vertauschen der beiden Paritäten.

### 4.2. Wenn beide übrigen Differenzen zurückbleiben

Seien in beiden Phasen stets $`D_B,D_C<G-62`$. Dann gelten nach (7)

```math
 \beta_B\ge27,\qquad \beta_C\le-27.
```

Die Hilfsaussage liefert am Ende der ersten Phase $`D_B\ge3,\ D_C\le-3`$. Beide Differenzen bewegen sich in der zweiten Phase weiter nur in der jeweiligen Richtung. Also ist dort $`\beta_A\le-6`$. Ein positiver Anstieg im Paar $`A,a`$ ist nach (5) unmöglich. Ein negativer einzelner Anstieg ist wegen $`D_A>8`$ ebenfalls unmöglich. Das widerspricht dem in jeder Phase erforderlichen einzelnen Anstieg.

### 4.3. Wenn eine weitere Differenz groß wird

Erreicht $`D_B`$ oder $`D_C`$ innerhalb der beiden Phasen mindestens $`G-62`$, so ist diese Differenz in der gesamten ersten Phase mindestens $`G-105`$. Hier verwenden wir

```math
 (G-62)^2-50M\ge(G-105)^2 .
```

Das Vorzeichen kann sich bis zum erreichten Wert nicht ändern, denn von jedem früheren Zeitpunkt bis dorthin steigt das Quadrat um höchstens $`20M`$. Die Schranke in der ersten Phase schließt auch einen Wechsel danach in dieser Phase aus.

Wenn $`D_B`$ so groß war, muss zum einzelnen Anstieg im Paar $`A,a`$ wegen (5) auch $`D_C\ge D_B-2\ge G-107`$ gelten. Es folgt $`D_C\ge G-162`$ in der gesamten ersten Phase. Wenn $`D_C`$ selbst die große Differenz war, gilt das ohnehin. Der einzelne Anstieg im Paar $`C,c`$ muss somit positiv sein. Dort ist $`D_B\ge D_A-2\ge G-19`$, also überall in der ersten Phase $`D_B\ge G-44`$. Beim einzelnen Anstieg im Paar $`A,a`$ erhalten wir nochmals $`D_C\ge D_B-2\ge G-46`$ und damit in der ganzen ersten Phase $`D_C\ge G-75`$. Für diese drei Schlüsse nutzen wir die Schwankungsschranke für die Quadrate und die Ungleichungen

```math
 \begin{aligned}
 (G-107)^2-40M&\ge(G-162)^2,\\
 (G-19)^2-40M&\ge(G-44)^2,\\
 (G-46)^2-40M&\ge(G-75)^2 .
 \end{aligned}
```

Alle gelten bereits bei $`G=220`$, $`M=G+11`$, und die Differenzen der beiden Seiten wachsen danach.

Damit liegen alle drei Differenzen durchgehend zwischen $`G-75`$ und $`G+11`$. Sie sind größer als acht und erfüllen die strikten Dreiecksungleichungen. Nach (5) ist jeder positive Anstieg einzeln und jeder negative Anstieg gekoppelt. Jeder gekoppelte Anstieg vermindert $`Q`$ um mindestens $`4(G-75)-4=4G-304`$. Die drei einzelnen Anstiege zusammen erhöhen $`Q`$ um höchstens $`6G+69`$. Wegen der Minimalität von $`Q`$ am Anfang gibt es daher höchstens zwei gekoppelte Anstiege in der gesamten Phase.

Sei $`p_i`$ die Anzahl gekoppelter Anstiege im Paar $`i`$. Beim einzelnen Anstieg von $`A`$ ist $`D_B-D_C\le2`$. Bis dahin ist $`D_B`$ höchstens um $`2p_B`$ gesunken und $`D_C`$ höchstens um eins gestiegen. Für die Anfangsdifferenzen gilt folglich

```math
 D_B-D_C\le3+2p_B,\quad
 D_C-D_A\le3+2p_C,\quad
 D_A-D_B\le3+2p_A .
```

Die Summe beliebiger zweier rechter Seiten ist höchstens zehn. Mit $`D_A=G`$ und der gemeinsamen Parität $`s\bmod2`$ erhalten wir für den Anfangszustand

```math
 D=(G,G-2b,G-2c),\qquad 0\le b,c\le5 . \tag{8}
```

### 4.4. Endlicher Ausschluss für beliebig große $`G`$

Die Datei [test372983LargeTails.py](../../tests/convergence/test372983LargeTails.py) führt die letzte Fallunterscheidung mit unbeschränkt großen ganzen Zahlen durch. Sie prüft alle 15 552 Kombinationen aus $`s\bmod12,\ G\bmod12`$ gleicher Parität, den 36 Paaren $`b,c`$ in (8) und den sechs Drehungen $`\theta`$.

In einer solchen Kombination sei $`g`$ das kleinste mögliche $`G\ge220`$. Die Rechnung verfolgt jeweils alle $`G=g+12k`$, $`k\ge0`$, gleichzeitig. Die Differenzen werden durch ihre Offsets $`d_i`$ in $`D_i=G+d_i`$ beschrieben. Beim reduzierten Summenparameter $`z=s\bmod12`$ und Abschlussbit $`p_i`$ hat der Platz $`j`$ des Paares $`i`$ die Gestalt

```math
 2w_j=(-1)^j G+u_j,\qquad
 u_j=z+p_i+(-1)^j d_i .
```

Für einen noch nicht abgeschlossenen Platz gilt nach (3)

```math
 4N_j=-G^2-2d_iG+z^2-d_i^2-2(u_{j-1}+u_{j-2})+8 .
```

Die Rundung auf $`t\equiv j+\theta\bmod6`$ fügt rechts eine feste Zahl aus $`0,4,\ldots,20`$ hinzu, da sich $`G`$ nur um Vielfache von 12 ändert. Die vierfache Zeit des nächsten Besuchs nach dem letzten Ereignis ergibt sich ebenfalls durch Addition einer festen Zahl zu dessen vierfacher Zeit. Nach Streichen von $`-G^2`$ sind daher alle Zeitvergleiche Vergleiche affiner Funktionen. Der Code verlangt jeweils dasselbe Ergebnis bei $`G=g`$ und für alle hinreichend großen $`G`$. Bei verschiedenen Ergebnissen würde die Rechnung mit einem Fehler abbrechen. Wegen der Affinität ist der Vergleich damit für den gesamten Bereich bewiesen.

Vor jeder Ereigniswahl überprüft das Programm, dass die Differenzen noch größer als acht sind und die strikten Dreiecksungleichungen erfüllen. Dafür genügt $`G=g`$. Nach (5) ist somit ein gerader Platz ein einzelner Anstieg, ein ungerader ein gekoppelter. Dies bestimmt die nächsten Offsets unabhängig von $`G`$.

Auch $`Q-Q_{\rm Anfang}`$ ist affin in $`G`$, da der gemeinsame Term $`3G^2`$ wegfällt. An einer Phasengrenze genügt ein strikt negativer Wert bei $`g`$ mit negativer Steigung zum Widerspruch. Innerhalb einer Phase genügt derselbe Test für

```math
 Q-Q_{\rm Anfang}+30(G+\max_i d_i+6).
```

Nach (6) wäre der Verlust bis zum Phasenende nicht mehr auszugleichen. Die in diesem Test benötigte Untergrenze $`H\ge13`$ folgt aus den großen Anfangsdifferenzen und wird im Programm zusätzlich kontrolliert.

Alle Kombinationen liefern in höchstens neun Phasen und höchstens 48 Ereignissen den Widerspruch. Damit ist $`G\le219`$ am gewählten Minimum bewiesen.

## 5. Endliche Bestimmung aller Zyklen

Gehe vom gewählten Minimum aus höchstens elf Phasen weiter, bis $`s\equiv0\bmod12`$. Wegen (6) gilt für das zwischenzeitliche Maximum $`M`$, sofern $`M\ge1`$,

```math
 M^2\le219^2+110M .
```

Also ist $`M\le280`$, denn $`281^2>219^2+110\cdot281`$. Die Differenzen sind am Ziel gerade. Wir verwenden ab jetzt wieder die ursprüngliche Platzreihenfolge mit $`\theta=0`$. Eine Rückdrehung erhält die Menge der möglichen geraden Tripel mit diesen Betragsschranken.

Die Datei [test372983Tails.c](../../tests/convergence/test372983Tails.c) untersucht die $`281^3=22\,188\,041`$ geraden Tripel in $`[-280,280]^3`$. Für jedes Tripel berechnet sie den Übergang von Abschnitt 2 über zwölf aufeinanderfolgende Phasen. Zuerst werden die folgenden acht Zustände und ihre angegebenen Übergänge geprüft.

```math
 \begin{aligned}
 (0,-2,0)&\longrightarrow(0,0,0)\longrightarrow(2,6,2)
             \longrightarrow(4,-2,-2)\longrightarrow(0,-2,0),\\
 (0,-2,2)&\longleftrightarrow(2,-4,0),\\
 (-4,0,2)&\longrightarrow(-4,0,2),\\
 (4,0,0)&\longrightarrow(4,0,0).
 \end{aligned}
```

Danach markiert das Programm einen Pfad erst als geprüft, wenn der Pfad einen bereits nachgewiesenen Zustand erreicht. Jeder Aufruf, der dies nicht innerhalb seiner Schrittgrenzen schafft, führt zum Abbruch mit Fehler. Dasselbe gilt bei falscher Parität oder Überschreitung der Sicherheitsgrenzen. Die Rechnung darf den Bereich der Anfangstripel zeitweise verlassen. Da sie nur ausschließen muss, dass ein tatsächlicher periodischer Zustand außerhalb der vier Zyklen verbleibt, ist es unerheblich, ob jedes künstlich eingesetzte Anfangstripel bei einer Folge vorkommt.

Für die C-Rechnung genügen vorzeichenbehaftete 32-Bit-Zahlen und vorzeichenlose 64-Bit-Zähler. Jede Eingabedifferenz einer Phase hat Betrag unter 2000, die konstruierten Plätze anfangs höchstens 1005. Jede Änderung eines Platzes wird auf Betrag unter 2000 geprüft. Die Produkte haben also Betrag unter vier Millionen. Auch die Schwellen mit den beiden Nachbarwerten und die höchstens 10 000 Ereignisse mit einer Wartezeit von höchstens sechs Stellen zusätzlich zur jeweils größeren Zeitschranke bleiben weit innerhalb der verwendeten Zeitgrenzen von zehn Millionen. Der größte Tabellenindex ist $`281^3-1`$.

Das Ergebnis sind genau die acht Zustände oben. Ein periodischer Zustand, der einen der acht Zustände erreicht, gehört selbst zu dessen Zyklus. Gleiche Zustände an derselben Phasengrenze liefern dieselben sechs tatsächlichen letzten Werte und folglich dieselbe gesamte Zukunft. Für ein festes, hinreichend großes gemeinsames $`s\equiv0\bmod12`$ können also keine neun paarweise verschiedenen Endverläufe vorliegen. Die acht im Satz genannten Repräsentanten bleiben nach dem unabhängigen, in Lean geprüften Permutationsbeweis aus [InitialValues.md](../InitialValues.md#2-a-class-with-eight-tails) paarweise verschieden und erfüllen die Quadratwurzelgrenzen. Damit ist die Anzahl acht exakt.

## 6. Reproduktion

Die Programme benötigen keine Downloads und keine Eingabedateien außer den angegebenen Quellen. In einer Umgebung mit Python 3 und einem C99-Compiler kann man aus dem Ordner der Quellen die folgenden Befehle ausführen.

```sh
python -B test372983LargeTails.py
cc -std=c99 -O3 test372983Tails.c -o test372983Tails
./test372983Tails
cc -std=c99 -O3 check372983Tails.c -o check372983Tails
python -B verify372983Tails.py
```

Die protokollierten Ergebnisse der ersten beiden Prüfungen sind

```text
checked starts 15552 max stages 9 max events 48
Verified 22188041 starts, 266256492 half-steps, 6749961411 events. Maximum at a boundary 283.
```

Der letzte Python-Test dient zur unabhängigen Fehlerkontrolle. Er berechnet die acht bekannten Startfolgen direkt bis zur Phasengrenze $`s=360`$ und findet dort genau die acht Zustände der Tabelle. Für weitere 1568 Vergleiche erhöht er den reduzierten Summenparameter um 12 000 000 und rechnet mit der ursprünglichen ganzzahligen Division. Er überspringt nur vollständige Umläufe, in denen garantiert jede Division unverändert bleibt. Alle 1568 Übergänge stimmten mit der C-Rechnung überein. Dieser Test ersetzt keinen der beiden vollständigen Ausschlüsse.
