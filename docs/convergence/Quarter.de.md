# Die vierte Wurzel als Fehlerschranke für A372983

**Satz.** Für beliebige nichtnegative ganzzahlige Anfangswerte der [Rekursion aus A372983](https://oeis.org/A372983) gilt

```math
 \frac{f(n)}{\sqrt n}\longrightarrow1
 \quad\Longrightarrow\quad
 f(n)=\sqrt n+O(n^{1/4}).
```

Zusammen mit [Basin.de.md](Basin.de.md) folgt die Alternative

```math
 f(n)=\sqrt n+O(n^{1/4})
 \qquad\text{oder}\qquad
 \liminf_{n\to\infty}
 \frac{\sum_{j=1}^6 f(n-j)}{\sqrt n}\ \ge 6{,}001 .
```

Die Konvergenzvoraussetzung ist für die ursprünglichen Anfangswerte längst durch die genauere Fehlerschranke aus [A372983.de.md](../A372983.de.md) erfüllt. Hier geht es um die möglichen Verhaltensweisen für beliebige Anfangswerte. Dieser Zusatz ist ein Papierbeweis mit einer eigenständigen endlichen Prüfung in [test372983Quarter.py](../../tests/convergence/test372983Quarter.py). Er ist nicht in Lean formalisiert.

## 1. Eine korrigierte Summe

Wir verwenden die Paare und vorgemerkten Abfälle aus den Abschnitten 1 bis 3 von [Basin.de.md](Basin.de.md). Die Voraussetzung sichert, dass alle dortigen lokalen Regeln ab einer festen Stelle gelten. Unmittelbar vor dem Schritt $`n`$ seien $`D_i`$ die drei Paardifferenzen, $`P_i`$ die Paarprodukte, $`S_i`$ die Paarsummen und $`S=\sum S_i`$. Für $`m=\sqrt n`$ gilt

```math
 P_i=n+O(m),\qquad S_i^2=D_i^2+4P_i.
```

Definiere

```math
 F(n)=\sum_{i=1}^3 \bigl(\sqrt{D_i^2+4n}-2\sqrt n\bigr).
```

Dann gilt $`F(n)=S(n)-6m+O(1)`$. Für große $`n`$ ist der absolute Fehler sogar kleiner als 30. Tatsächlich hat ein Paarprodukt nach der Rekursion und der Vormerkung eines Abfalls einen Abstand von höchstens $`5m`$ zu $`n`$. Rationalisieren der Differenz der Wurzeln liefert für jedes Paar einen Fehler unter 10.

Bei unveränderten Differenzen ist $`F`$ nicht steigend. Ein Ereignis erhöht $`F`$ um höchstens 2, da eine einzige Differenz um höchstens 2 geändert wird und die Ableitung der Wurzelfunktion bezüglich dieser Differenz höchstens 1 im Betrag ist.

Wir werden zeigen, dass $`F`$ beschränkt bleibt. Angenommen, wir betrachten eine Folge von Stellen $`n\to\infty`$ mit $`F(n)\to\infty`$. Setze

```math
 G=\max_{i}|D_i(n)|.
```

Wegen $`D_i=o(m)`$ und

```math
 \sqrt{D_i^2+4n}-2m=\frac{D_i^2}{\sqrt{D_i^2+4n}+2m}
```

gilt $`G=o(m)`$ und $`G/\sqrt m\to\infty`$. Nach Übergang zu einer Teilfolge existieren die Grenzwerte $`u_i=\lim D_i(n)/G`$ mit $`\max_i|u_i|=1`$.

## 2. Die drei Grenzdifferenzen sind nicht gleich

Auf einem Fenster von $`Km`$ Stellen für festes $`K`$ ändert sich jede Differenz nur um $`O_K(\sqrt m)`$, wie in Abschnitt 2 von [Basin.de.md](Basin.de.md) bewiesen. Nach Division durch $`G`$ ist das $`o(1)`$. Deshalb gilt Abschnitt 4 desselben Beweises mit $`G`$ als Normierung der Differenzen unverändert. Dort werden lediglich die Vorzeichen der unbeschränkt wachsenden Differenzen und ihrer paarweisen Differenzen benötigt.

Wir erhalten bei nicht drei gleichen $`u_i`$, mit $`K=2000`$ und $`n'=n+\lfloor Km\rfloor`$,

```math
 S(n')-S(n)\le2{,}5K+95+o(1).
```

Da $`6(\sqrt{n'}-\sqrt n)=3K+o(1)`$, ist $`F(n')<F(n)`$. Auch für die Zwischenstellen $`n\le j\le n'`$ gilt $`F(j)\le F(n)+10000`$, denn (2) in [Basin.de.md](Basin.de.md) begrenzt die einzelnen Anstiege aller drei Paare zusammen durch $`3(1+Km/(0{,}80m-3))`$.

## 3. Gleichgerichtete Grenzdifferenzen

Wenn die drei $`u_i`$ gleich sind, so sind sie alle 1 oder alle $`-1`$. Wir nennen nun die drei kleineren Werte $`A,B,C`$ und die drei größeren $`a,b,c`$. Die zeitliche Ordnung ist wie zuvor $`A,c,B,a,C,b`$. Für jedes Paar gilt

```math
 H_i-L_i=G+o(G),\qquad H_i+L_i=2m+o(G).
```

Die zweite Gleichung folgt aus der Produktformel und $`G=o(m)`$. Alle kleinen Werte unterscheiden sich untereinander um $`o(G)`$, ebenso die großen. Dies gilt gleichmäßig auf jedem Fenster von $`O(m)`$ Stellen.

Die kleine Position kann nicht fallen. In der Differenzformel (2) aus [Rotation.de.md](Rotation.de.md) ist der Zähler mindestens $`-L_i+o(G)`$ und der Nenner ist $`H_i`$. Die untere Schranke ist deshalb strikt größer als $`-1`$. Jeder kleine Anstieg muss wegen des Unterschieds von mehr als acht mit dem Abfall seines großen Partners einhergehen. Eine große Erhöhung erfolgt immer einzeln.

Damit gibt es zwei Arten von Ereignissen. Die kleine Erhöhung ändert die positive Differenz $`H_i-L_i`$ um $`-2`$, die große um $`+1`$. Diese Änderungen nennen wir die Punktwerte. Wir zeigen als entscheidenden Schritt, dass innerhalb von höchstens 41 Ereignissen die Summe der Punktwerte strikt negativ wird.

### Abstände im betrachteten Fenster

Vor jedem Schritt $`t`$ ist jedes Paarprodukt zwischen

```math
 t+2m+o(G)\quad\text{und}\quad t+2m+L_i+o(G).
```

Dies folgt wie in (3) von [Rotation.de.md](Rotation.de.md) aus der letzten großen Berechnung des betreffenden Paares, gegebenenfalls dem vorgemerkten Wert. Die beiden Nachbarwerte im Zähler sind zusammen $`2m+o(G)`$. Bei einem Ereignis liegt das alte Produkt am unteren Rand bis auf $`o(G)`$.

Die Wartezeit bis zum nächsten Ereignis desselben Paares ist folglich $`m+o(m)`$ nach einer großen Erhöhung. Nach einer kleinen Erhöhung ist sie $`G+o(G)`$, weil sich das Produkt dabei um $`H_i-L_i-1`$ erhöht. Im gesamten Argument reichen Fenster von $`200m`$ in jeder Richtung, weil spätestens nach $`2m`$ Stellen jedes Paar wieder ein Ereignis haben muss.

### Begrenzung auf endlich viele Verschiebungen

Ist die Punktesumme bereits in einem der ersten neun Anfangsabschnitte negativ, so ist nichts mehr zu zeigen. Andernfalls müssen unter den ersten neun Ereignissen mindestens sechs große Erhöhungen liegen. Sie betreffen alle drei Paare. Wäre eines nicht vertreten, so hätte ein anderes mindestens drei große Erhöhungen. Das erfordert mindestens $`2m+o(m)`$ Stellen. Das fehlende Paar kann aber bis zu seinem ersten Ereignis höchstens $`m+o(m)`$ warten und nach seinen höchstens drei kleinen Erhöhungen jeweils nur $`o(m)`$ Stellen. Das ist unmöglich.

Bei einer großen Erhöhung an der Position $`a`$ gilt $`(C-B)+(b-c)\le2`$. Ist $`C>B`$, muss $`b-c\ge C-B`$ gelten. Andernfalls wäre

```math
 Cc-Bb\ge B+(C-B)(c-B)\ge B+G+o(G),
```

während die Produktgrenzen $`Cc-Bb\le B+o(G)`$ liefern. Es folgt $`C-B\le1`$. Entsprechend gilt die jeweilige zyklische Schranke zum Zeitpunkt der ersten großen Erhöhung der anderen Paare.

Am Beginn des Fensters sind deshalb die gerichteten Differenzen $`C-B,A-C,B-A`$ jeweils höchstens 1 zuzüglich der Zahl der kleinen Erhöhungen des jeweils abgezogenen Werts. Da es insgesamt höchstens drei kleine Erhöhungen in den ersten neun Ereignissen gibt, ist jede Summe von zwei dieser gerichteten Differenzen höchstens 5. Auch jede einzelne ist höchstens 4. Somit ist die Spannweite der drei kleinen Werte höchstens 5.

### Eine ganzzahlige Fallprüfung

Bezeichne unmittelbar vor dem ersten Ereignis die jeweiligen Minima mit $`D,H`$ und die Verschiebungen von diesen Minima mit $`l_i,h_i`$. Die erste große Erhöhung ist ohne Einschränkung an $`a`$, denn andernfalls ist entweder bereits der erste Punktwert negativ oder man kann die Positionen zyklisch drehen.

Für jedes Paar $`i`$ ist dessen Produkt relativ zum ersten Paar

```math
 P_i-P_0
 =D(l_i+h_i-l_0-h_0)+(H-D)(l_i-l_0)+l_i h_i-l_0 h_0 .
```

Die $`l_i`$ sind durch 5 beschränkt. Aus den Produktgrenzen folgt zunächst $`|h_i-h_j|\le6+o(1)`$ für alle Paare, also $`0\le h_i\le6`$. Das Produkt $`P_0`$ liegt am unteren Rand. Daher

```math
 o(G)\le P_i-P_0 \le D+o(G).
```

Da $`H-D\sim G\to\infty`$ und $`G=o(D)`$, folgt in lexikographischer Ordnung

```math
 (0,0)\le (l_i+h_i-l_0-h_0,\ l_i-l_0)\le(1,0).
```

Genau diese Bedingungen, die Grenzen und die Richtungsbedingung für die erste große Erhöhung verwendet „states“ in [test372983Quarter.py](../../tests/convergence/test372983Quarter.py).

Für die Fristen gelten die Formeln aus Abschnitt 4 von [Rotation.de.md](Rotation.de.md). Die nächste Erhöhung wird an der ersten passenden Position mit Index mindestens $`w_jw_{j+3}-w_{j-1}-w_{j-2}+2`$ fällig. Die erste große Erhöhung liegt am auf die passende Restklasse aufgerundeten Termin oder sechs Stellen später. Die Begründung dafür verwendet nur die Änderungen um höchstens eins.

Hier vereinfacht sich jede Zeit nach Abzug von $`DH-D-H`$ zu

```math
 pD+q(H-D)+r.
```

Die Koeffizienten sind ganze Zahlen aus einer endlichen Menge, da nur eine feste Zahl von Ereignissen betrachtet wird. Der Vergleich zweier Zeitpunkte stimmt deshalb für hinreichend große Indizes mit dem lexikographischen Vergleich der Tripel $`(p,q,r)`$ überein. Das Programm berücksichtigt nach jedem Ereignis sowohl die aufgerundete Frist als auch den ersten zeitlich späteren Index der betreffenden Position und wählt das früheste der sechs Maxima.

Die Ausführung mit `python -B test372983Quarter.py` findet 74 Anfangstupel und prüft einschließlich der Reste von $`D,H`$, der zyklischen Position und der zwei möglichen Anfangszeiten genau 31.968 Starts. Die Punktesumme wird in allen Fällen nach spätestens 41 Ereignissen strikt negativ. Ihr größter Zwischenwert ist 13. Da jede mögliche Folge von Gegenbeispielen durch Teilfolgenwahl auf eines dieser endlich vielen Anfangstupel mit festen Resten und Anfangszeittyp führt, gilt der Schluss für alle hinreichend späten Fenster der betrachteten Teilfolge.

## 4. Abnahme der korrigierten Summe

Bis zum Ende der so gefundenen Gruppe aus höchstens 41 Ereignissen hat sich jede der drei positiven Differenzen um eine beschränkte Zahl geändert, ihre Summe aber um mindestens eins verringert. Halten wir im Ausdruck für $`F`$ zunächst $`n`$ fest. Die Ableitung jedes Summanden bezüglich der positiven Differenz beträgt im gesamten durchlaufenen Wertebereich

```math
 \frac{G}{2m}\,(1+o(1)).
```

Deshalb ist die Änderung bei festem $`n`$ höchstens $`(-1+o(1))G/(2m)<0`$. Der Übergang zur späteren Zeit kann den Ausdruck nur weiter verkleinern. Also gibt es einen späteren Index $`n'`$ mit $`F(n')<F(n)`$. An jeder Zwischenstelle gilt $`F(j)\le F(n)+82`$, da höchstens 41 Ereignisse vorliegen.

## 5. Schluss

Es gibt eine Konstante $`C`$, so dass von jeder genügend späten Stelle $`n`$ mit $`F(n)>C`$ aus ein späterer Index $`n'>n`$ existiert mit

```math
 F(n')\le F(n),\qquad
 F(j)\le F(n)+10000\quad(n\le j\le n').
```

Andernfalls ließe sich eine Folge von Gegenbeispielen mit $`F(n)\to\infty`$ wählen. Nach Teilfolgenwahl würde einer der beiden bewiesenen Fälle gelten.

Von Stellen mit $`F(n)\le C`$ gehe man jeweils nur einen Schritt vorwärts. Dann ist $`F(n+1)\le C+2`$. Sonst verwende man den eben bewiesenen Übergang. Die Endwerte bleiben beschränkt und die Zwischenwerte übersteigen sie um höchstens 10000. Also gilt $`F(n)=O(1)`$.

Durch Rationalisieren wie in Abschnitt 1 folgt $`D_i^2=O(m)`$. Wegen $`S_i=\sqrt{D_i^2+4n}+O(1)=2m+O(1)`$ liegt jeder Wert des Paares innerhalb von $`O(\sqrt m)`$ um $`m`$. Der Übergang von den vorgemerkten Werten zu $`f`$ ändert das Ergebnis nur um $`O(1)`$. Damit ist $`f(n)=\sqrt n+O(n^{1/4})`$ bewiesen.
