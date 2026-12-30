# Warum relative Konvergenz hier beschränkte absolute Fehler erzwingt

**Satz.** Für beliebige nichtnegative ganzzahlige Anfangswerte der [Rekursion aus OEIS A372983](https://oeis.org/A372983) sind die folgenden Aussagen äquivalent.

1. $`f(n)/\sqrt n\to1`$.
2. $`f(n)=\sqrt n+O(1)`$.
3. $`\displaystyle\liminf_{n\to\infty}\frac{f(n-1)+\dots+f(n-6)}{\sqrt n}<6{,}001`$.

Die Konstante in der absoluten Fehlerschranke darf zunächst von den Anfangswerten abhängen. Die Äquivalenz allein sagt nicht, ob die drei Bedingungen für jedes einzelne Anfangstripel erfüllt sind. Das beweist [Convergence.de.md](Convergence.de.md).

[Basin.de.md](Basin.de.md) beweist $`3\Rightarrow1`$. Die Richtung $`2\Rightarrow3`$ ist unmittelbar. Wir beweisen hier $`1\Rightarrow2`$, ausgehend vom Satz aus [Quarter.de.md](Quarter.de.md). Die Zusatzargumentation ist ein Papierbeweis. Sie verwendet dessen endliche, ganzzahlige Prüfung [test372983Quarter.py](../../tests/convergence/test372983Quarter.py) ohne weitere Enumeration.

## 1. Was an einer Position geschehen kann

Wir verwenden die Größen $`b_i=f(i)+1,\ S_i,\ D_i,\ P_i`$ und die vorgemerkten Abfälle aus [Basin.de.md](Basin.de.md) und [Quarter.de.md](Quarter.de.md). Mit $`m=\sqrt n`$ ergibt die Voraussetzung nach dem Viertelpotenzsatz

```math
 D_i(n)=O(\sqrt m),\qquad S_i(n)=2\sqrt n+O(1). \tag{1}
```

Die zweite Folgerung benutzt $`S_i^2=D_i^2+4P_i`$ und $`P_i=n+O(m)`$. Alle Summen und Differenzen gelten unmittelbar vor Schritt $`n`$. Jede Paarsumme steigt nur bei einem einzelnen Anstieg in ihrem Paar, dann um genau eins. Ein gekoppelter Anstieg und Abfall ändert die betreffende Differenz um zwei und lässt die Paarsumme gleich.

Wähle $`B\ge1`$ so, dass für alle hinreichend großen Indizes $`t`$ und alle drei Paare

```math
 |S_i(t)-2\sqrt t|\le B.
```

Fixiere eine ganze Zahl $`K>100(B+20)`$. Auf $`[n,n+\lfloor Km\rfloor]`$ ist $`2\sqrt t=2m+O_K(1)`$. Für jedes Paar gibt es auf dem ganzen Fenster höchstens $`K+2B+2`$ einzelne Anstiege. Umgekehrt muss auf jedem Teilfenster der Länge mindestens $`\lfloor Km\rfloor/5-2`$ jedes Paar mehr als 17 solche Anstiege haben. Denn die Änderung von $`2\sqrt t`$ beträgt dort mindestens $`K/5-o(1)`$.

## 2. Die Quadrate der Paardifferenzen können nur wenig wachsen

Setze $`G=\max_i|D_i(n)|`$. Wir betrachten eine Folge von Stellen $`n\to\infty`$, an denen $`G\to\infty`$. Wir behaupten für beliebige $`n\le s\le t\le n+\lfloor Km\rfloor`$ und jedes Paar

```math
 D_i(t)^2\le D_i(s)^2+O_{K,B}(G). \tag{2}
```

Beschränke die Betrachtung zunächst auf die Zeit bis zur ersten Überschreitung der Grenze $`2G`$ durch eine der drei absoluten Differenzen, den Überschreitungsschritt eingeschlossen. Wegen der Änderung um höchstens zwei ist jede absolute Differenz hier höchstens $`2G+2`$. Alle verbuchten und tatsächlichen Werte liegen daher nach (1) bei $`m+O_{K,B}(G)`$. Das gilt auch für eine feste Zahl von Randstellen nach außen, da die Änderungen nach sechs Schritten beschränkt sind.

Zerlege das Teilfenster bei den einzelnen Anstiegen des betrachteten Paares. Ihre Anzahl ist durch eine feste Konstante beschränkt. Jeder solche Anstieg ändert das Quadrat der Differenz um $`O(G)`$.

Zwischen zwei solchen Anstiegen ist $`S_i`$ konstant. Wenn kein gekoppeltes Ereignis dieses Paares eintritt, bleibt auch $`D_i`$ konstant. Andernfalls seien $`t_1,t_2`$ die Zeitpunkte des ersten bzw. letzten gekoppelten Ereignisses im betrachteten Stück. Vor $`t_1`$ muss das Paarprodukt höchstens der Zähler sein, der den Anstieg auslöst. Also

```math
 P_i^{\rm Anfang}\le t_1+2m+O_{K,B}(G).
```

Das Produkt unmittelbar vor dem letzten Anstieg ist nach der Berechnung an $`t_2-3`$ mindestens $`t_2+2m-O_{K,B}(G)`$. Ein gekoppelter Anstieg und Abfall ändert das Produkt um höchstens $`2G+3`$. Somit

```math
 P_i^{\rm Ende}\ge t_2+2m-O_{K,B}(G).
```

Wegen $`t_2\ge t_1`$ und der gleich gebliebenen Paarsumme folgt

```math
 (D_i^{\rm Ende})^2-(D_i^{\rm Anfang})^2
   =4(P_i^{\rm Anfang}-P_i^{\rm Ende})\le O_{K,B}(G).
```

Das beweist (2) durch Addition über die beschränkte Zahl von Stücken. Zugleich schließt die Schranke die angenommene Überschreitung von $`2G`$ aus, denn $`G^2+O_{K,B}(G)<4G^2`$ für hinreichend großes $`G`$. Damit gilt (2) im ganzen Fenster.

## 3. Abstieg im Fall verschiedener normierter Differenzen

Wir betrachten jetzt die ganze Zahl

```math
 Q(t)=\sum_{i=1}^{3}D_i(t)^2.
```

Wir wollen zeigen, dass es bei hinreichend großem $`G`$ einen späteren Index im betrachteten Fenster mit strikt kleinerem $`Q`$ gibt. Angenommen, dies scheitert entlang einer Folge mit $`G\to\infty`$. Nach Übergang zu einer Teilfolge existieren die Grenzwerte $`u_i=\lim D_i(n)/G`$ mit $`\max_i |u_i|=1`$.

Wegen $`Q(t)\ge Q(n)`$ kann kein einzelnes Quadrat im Fenster um mehr als $`O_{K,B}(G)`$ sinken. Sonst könnten die Zuwächse der beiden anderen Quadrate nach (2) den Rückgang nicht kompensieren. Folglich bleibt

```math
 D_i(t)/G=u_i+o(1)
```

gleichmäßig im ganzen Fenster. Ein Vorzeichenwechsel bei $`u_i\ne0`$ wäre nur über einen Betrag höchstens zwei möglich und würde demnach ausgeschlossen. Für $`u_i=0`$ folgt die Behauptung direkt aus (2).

Wenn die drei $`u_i`$ nicht alle gleich sind, greift die Richtungsbetrachtung in den Abschnitten 3 und 4 von [Basin.de.md](Basin.de.md). Die dort verwendeten Vorzeichen bleiben bei Normierung durch $`G\to\infty`$ unverändert. Entweder kann ein Paar während des gesamten Fensters keinen einzelnen Anstieg haben oder das Fenster zerfällt in höchstens fünf Teilfenster, in denen jeweils ein Paar höchstens 17 einzelne Anstiege hat. Mindestens eines der Teilfenster hat Länge mindestens $`\lfloor Km\rfloor/5-2`$. Beides widerspricht der unteren Schranke aus Abschnitt 1.

## 4. Abstieg im gleichgerichteten Fall

Sind alle $`u_i`$ gleich, so sind die drei positiven Differenzen „groß minus klein“ gleich $`G+o(G)`$, nach Vertauschung der Paritäten falls erforderlich. Nach (1) sind alle Paarsummen $`2m+O_{K,B}(1)`$. Damit unterscheiden sich die jeweils drei kleinen bzw. großen Werte untereinander nur um $`o(G)`$.

Jetzt ist der endliche Teil von Abschnitt 3 in [Quarter.de.md](Quarter.de.md) anwendbar. Die dort zunächst stärkere Voraussetzung $`G/\sqrt m\to\infty`$ wurde vor der Fallprüfung lediglich benutzt, um die gleichmäßige Kontrolle der normierten Differenzen im Fenster und $`S_i=2m+o(G)`$ zu erhalten. Hier folgen die gleichen Eigenschaften aus (1), (2) und der Annahme eines ausbleibenden Abstiegs. Die Fallprüfung selbst benötigt $`G\to\infty,\ G=o(m)`$ und diese gleichmäßigen Eigenschaften.

Für die Verwendung am linken Rand genügt die Kontrolle im Vorwärtsfenster. Die Produktgrenzen benutzen höchstens eine feste Zahl früherer Stellen, die wegen der beschränkten Sechserschritte unschädlich sind. Für den Ausschluss einer fehlenden großen Position unter den ersten neun Ereignissen kann man direkt ihre Produkte vergleichen. Falls eines der Paare dort keine große Erhöhung hat, wächst sein Produkt in dieser Zeitspanne um höchstens $`3G+o(G)`$. Nach den Produktgrenzen ist die Zeitspanne deswegen höchstens $`m+o(m)`$. Andererseits kommen bei einem der anderen Paare mindestens drei große Erhöhungen vor, was zwischen erster und letzter mindestens $`2m+o(m)`$ Stellen erfordert. Die ersten 41 Ereignisse passen in das Vorwärtsfenster, weil jede Paarsumme dort um mehr als 41 wächst.

Somit gibt es eine Gruppe aus höchstens 41 Ereignissen, an deren Ende die Summe der drei positiven Differenzen um mindestens eins kleiner ist. Bezeichne ihre Änderungen mit $`e_i`$. Da die einzelnen Änderungen der ganzen Gruppe beschränkt sind, folgt

```math
 \Delta Q=\sum_i\big(2(G+o(G))e_i+e_i^2\big)
           =2G\sum_i e_i+o(G)\le-2G+o(G)<0.
```

Auch dieser Fall widerspricht der Annahme.

## 5. Beschränktheit

Es gibt also eine feste Schranke $`C`$, so dass von jeder genügend späten Stelle $`n`$ mit $`Q(n)>C`$ aus ein späterer Index $`n'`$ mit $`Q(n')<Q(n)`$ erreichbar ist und sämtliche Zwischenwerte höchstens $`12Q(n)`$ betragen. Die Kontrolle der Zwischenwerte folgt aus der in Abschnitt 2 bewiesenen Grenze $`2G`$.

Bei $`Q(n)\le C`$ gehe man nur einen Schritt weiter. Der nächste Wert ist dann höchstens $`C+4\sqrt C+4`$. Sonst verwende man den bewiesenen Abstieg. Die Endpunkte dieser fortgesetzten Übergänge bleiben beschränkt und die Zwischenwerte damit ebenfalls. Also sind alle Paardifferenzen beschränkt. Zusammen mit (1) folgt $`b_n=\sqrt n+O(1)`$ und somit $`f(n)=\sqrt n+O(1)`$.
