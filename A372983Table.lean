import A372983Totals

/-! Die Tafeln A_h, B_h, ihre Spiegelung, Mittelwert und Varianz aus Abschnitt 6. -/

namespace A372983.Distribution
open A372983 A372983.Family

def tafelA (i : Fin 8) : List ℕ :=
  match i.val with
  | 0 | 1 | 2 | 3 => [6,23,43,43,23,6,0]
  | 4 | 5 => [6,26,40,40,26,6,0]
  | 6 => [4,24,44,44,24,4,0]
  | _ => [8,20,44,44,20,8,0]

def tafelB (i : Fin 8) : List ℕ :=
  match i.val with
  | 0 | 1 | 2 | 3 => [3,16,32,42,32,16,3]
  | 4 | 5 => [2,18,32,40,32,18,2]
  | 6 => [0,20,24,56,24,20,0]
  | _ => [0,16,36,40,36,16,0]

theorem tafel_blocks : ∀ i : Fin 8, ∀ r : Fin 6, ∀ k : Fin 7,
    za i r k + zb i r k = rowGain i r k := by decide +kernel

theorem tafel : ∀ i : Fin 8, ∀ k : Fin 7,
    gA i k = (tafelA i).getD k 0 ∧ gB i k = (tafelB i).getD k 0 := by decide +kernel

/-- A_h = A_{1-h}, B_h = B_{2-h}, A_4 = 0, A_h+B_h = Q(h), Gesamtgewicht 288. -/
theorem tafel_spiegel : ∀ i : Fin 8,
    (∀ k : Fin 6, gA i k = gA i (5-k)) ∧ gA i 6 = 0 ∧
    (∀ k : Fin 7, gB i k = gB i (6-k)) ∧
    (∀ k : Fin 7, gA i k + gB i k = weight i k) ∧
    partSum (fun k => gA i k + gB i k) 7 = 288 := by decide +kernel

/-- Zaehler der Varianz: 4 * Summe (A_h (h-1/2)^2 + B_h (h-1)^2), in ganzen Zahlen. -/
def streu (i : Fin 8) : ℤ :=
  (Finset.range 7).sum fun k =>
    (gA i k:ℤ)*(2*((k:ℤ)-2)-1)^2 + (gB i k:ℤ)*(2*((k:ℤ)-2)-2)^2

theorem streu_wert : ∀ i : Fin 8, streu i =
    (match i.val with | 0 | 1 | 2 | 3 => 1784 | 4 | 5 => 1824 | 6 => 1552 | _ => 1648) := by
  decide +kernel

/-- 1/48 + (1/288) * streu/4 ergibt genau die vier Varianzen des Papiers. -/
theorem varianzen : (1/48 + 1784/(4*288) : ℚ) = 113/72 ∧ (1/48 + 1824/(4*288) : ℚ) = 77/48 ∧
    (1/48 + 1552/(4*288) : ℚ) = 197/144 ∧ (1/48 + 1648/(4*288) : ℚ) = 209/144 := by norm_num




end A372983.Distribution
