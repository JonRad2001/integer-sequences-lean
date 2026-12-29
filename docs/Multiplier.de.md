# Wann ergibt die Regel von A382822 eine Permutation?

Die [Folge A382822](https://oeis.org/A382822) von Enrique Navarrete verwendet den Multiplikator 3. Die folgende Verallgemeinerung bestimmt alle positiven ganzzahligen Multiplikatoren, für die das Ergebnis eine Permutation ist.

## Satz

Für eine feste positive ganze Zahl $d$ beginne mit 1. Auf eine ungerade Zahl folgt die kleinste noch nicht verwendete positive gerade Zahl. Auf $2t$ folgt $t$, wenn $t$ noch nicht aufgetreten ist, und sonst $dt$.

**Die Folge enthält jede positive ganze Zahl genau einmal, wenn und nur wenn $d$ keine Zweierpotenz ist.** Hier zählt $1=2^0$ als Zweierpotenz.

Die Aussage enthält den Fall $d=3$ des OEIS-Eintrags. Sie umfasst auch gerade Multiplikatoren wie 6, 10 und 12, bei denen die Anzahl der Faktoren 2 während eines Schrittes gleich bleiben oder wachsen kann.

## Beweis

Nach jedem Auftreten von $2x$ ist $x$ spätestens beim nächsten Schritt in der Liste. Entweder war $x$ bereits enthalten oder es folgt unmittelbar. Wir verwenden diese einfache Beobachtung mehrfach.

**1. Keine Wiederholung für $d>2$.** Induktiv zeigen wir zugleich, dass jedes neue Glied positiv und bisher unbenutzt ist und dass vor jedem Glied der Form $dr$ bereits $2r$ vorkam.

Für das erste Glied 1 ist alles erfüllt. Bei der Auswahl der kleinsten freien geraden Zahl gilt die Zusatzbedingung, denn $2r<dr$. Nach $2t$ mit bereits aufgetretenem $t$ ist der nächste Wert $dt$. Wäre $dt$ schon früher erschienen, müsste davor nach der Zusatzbedingung $2t$ gestanden haben. Das widerspricht der Neuheit des aktuellen $2t$. Die Zusatzbedingung ist wegen dieses unmittelbaren Vorgängers erfüllt.

Bleibt der Fall, dass $t$ nach $2t$ erstmals erscheint. Ist $t=dr$, so steht unmittelbar davor $2dr=d(2r)$. Nach der Induktionsannahme kam $4r$ vor diesem Vorgänger vor. Spätestens einen Schritt nach $4r$ war auch $2r$ schon da. Also gilt die Zusatzbedingung auch hier. Dies beendet die Induktion.

**2. Keine unendliche gerade Endfolge für $d$ ohne Zweierpotenzdarstellung.** Angenommen, ab einem Index $s$ seien alle Werte gerade. Auf einem solchen Abschnitt wird in jedem Schritt entweder halbiert oder mit $d/2$ multipliziert. Daher gilt für $s\le p\le i$

$$
2^{i-p}a(i)=d^k a(p)
$$

mit einem ganzzahligen $k\ge0$, der die Schritte mit dem Multiplikator $d/2$ zählt.

Da $d$ keine Zweierpotenz ist, gilt $d>2$. Nach Schritt 1 sind die Werte paarweise verschieden und deshalb ab jedem hinreichend großen Index größer als jede vorgegebene Schranke. Wähle $i$ so groß, dass $a(i)$ mehr als doppelt so groß ist wie sämtliche Werte vor $s$. Falls $a(i)/2$ schon an einer Stelle $p$ stand, muss $p\ge s$ sein. Die Gleichung für den Abschnitt von $p$ bis $i$ liefert dann

$$
2^{i-p+1}=d^k.
$$

Das ist unmöglich. Bei $k=0$ wäre die rechte Seite 1. Bei $k>0$ wäre $d$ ein Teiler einer Zweierpotenz und damit selbst eine Zweierpotenz. Somit muss ab einer festen Stelle jeder Schritt halbieren. Eine unendliche streng fallende Folge positiver ganzer Zahlen ist ausgeschlossen.

**3. Vollständigkeit.** Wir haben unendlich viele ungerade Glieder, nach denen jeweils die kleinste noch freie positive gerade Zahl gewählt wird. Für kein $x\ge1$ kann $2x$ dauerhaft fehlen. Sonst müssten alle diese Auswahlen verschiedene Werte der endlichen Menge $\{2,4,\ldots,2x\}$ sein. Nach der Beobachtung zu Beginn erscheint auch jedes $x$. Zusammen mit Schritt 1 ergibt das die Permutation.

**4. Notwendigkeit.** Nun sei $d$ eine Zweierpotenz. Gäbe es eine Permutation, dürfte die 1 nur am Anfang stehen. Als erster gerader Wert folgt 2. Nach einer geraden Zweierpotenz liefern beide zulässigen Übergänge wieder eine Zweierpotenz. Die einzige ungerade Zweierpotenz ist 1, die unter der Annahme der Permutation nicht erneut vorkommen darf. Folglich wären alle Werte Zweierpotenzen. Damit fehlt die 3, ein Widerspruch.

## Formale Prüfung

A382822Family.lean enthält die rekursive Konstruktion der Folge und den Äquivalenzbeweis für alle positiven Multiplikatoren. Das Theorem original spezialisiert den Satz auf $d=3$. Ein verwandtes Kriterium für eine andere Regel bewies Mateusz Kwaśnicki schon 2004. Die [Quellenübersicht](../SOURCES.md) erläutert den Unterschied. Der [allgemeine Beweis](GreedyDivision.md) erlaubt auch größere Teiler und andere Ersatzfunktionen.
