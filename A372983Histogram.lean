import A372983Examples

/-!
For each phase the seven bins correspond to the integer errors
-2, -1, 0, 1, 2, 3, 4. Entries of law have common denominator 288.
The exact quadratic identity holds from the first boundary onward.
-/

namespace A372983.Family

def gainTable (i : Fin 8) : List ℕ :=
  match i.val with
  | 0 => [5,10,15,22,10,8,2]
  | 1 => [1,11,21,16,18,5,0]
  | 2 => [3,11,17,20,13,7,1]
  | 3 => [0,7,22,27,14,2,0]
  | 4 => [1,8,19,28,12,4,0]
  | 5 => [3,14,17,12,17,8,1]
  | 6 => [1,11,17,25,12,6,0]
  | _ => [2,9,20,21,14,6,0]

def law (i : Fin 8) : List ℕ :=
  match i.val with
  | 0 | 1 | 2 | 3 => [9,39,75,85,55,22,3]
  | 4 | 5 => [8,44,72,80,58,24,2]
  | 6 => [4,44,68,100,48,24,0]
  | _ => [8,36,80,84,56,24,0]

def weight (i : Fin 8) (k : Fin 7) : ℕ := (law i).getD k.val 0

def gain (i : Fin 8) (k : Fin 7) : ℕ := (gainTable i).getD k.val 0

theorem gain_correct : ∀ i : Fin 8, ∀ k : Fin 7, sixGain i k.val = gain i k := by
  decide +kernel

theorem weight_bound : ∀ i : Fin 8, ∀ k : Fin 7, weight i k ≤ 100 := by
  decide +kernel

theorem weight_table : ∀ i : Fin 8, ∀ k : Fin 7,
    weight i k = gain i k + gain (turn i) k + gain (turn (turn i)) k +
      gain (turn (turn (turn i))) k := by decide +kernel

theorem weight_eq (i : Fin 8) (k : Fin 7) :
    weight i k = sixGain i k + sixGain (turn i) k + sixGain (turn (turn i)) k +
      sixGain (turn (turn (turn i))) k := by
  simp only [gain_correct,weight_table]

def intercept (i : Fin 8) (k : Fin 7) : ℕ :=
  sixCount i k + sixCount (turn i) k + sixCount (turn (turn i)) k +
  sixCount (turn (turn (turn i))) k + sixGain (turn i) k +
  2*sixGain (turn (turn i)) k + 3*sixGain (turn (turn (turn i))) k

def edge (u : ℕ) : ℕ := cut (4*u)

theorem edge_eq (u : ℕ) : edge u = 576*(u+1)^2 := by unfold edge cut; ring

theorem one_period {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (u : ℕ) (k : Fin 7) :
    tally f k (edge (u+1)) = tally f k (edge u) + intercept i k + 4*u*weight i k := by
  have ha := orbit_all hr hi (4*u)
  rw [orbit_full] at ha
  obtain ⟨hb,h0⟩ := six_rows hr ha
  obtain ⟨hc,h1⟩ := six_rows hr hb
  obtain ⟨hd,h2⟩ := six_rows hr hc
  obtain ⟨_,h3⟩ := six_rows hr hd
  unfold edge
  rw [show 4*(u+1) = 4*u+1+1+1+1 by omega,h3.2,h2.2,h1.2,h0.2,weight_eq]
  unfold intercept
  ring

theorem quadratic {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (u : ℕ) (k : Fin 7) :
    tally f k (edge u) + 2*u*weight i k =
    tally f k 576 + u*intercept i k + 2*u^2*weight i k := by
  induction u with
  | zero =>
    rw [show edge 0 = 576 by decide]
    simp
  | succ u ih =>
    rw [one_period hr hi]
    calc
      _ = (tally f k (edge u)+2*u*weight i k) + intercept i k +
          (4*u+2)*weight i k := by ring
      _ = _ := by rw [ih]; ring




end A372983.Family
