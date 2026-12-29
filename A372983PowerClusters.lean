import A372983PowerLocal

/-!
The maximum weight S stays fixed, and the oldest term drops by at
least one at each backward step. Thresholds now have fixed degree.
-/

namespace A372983.Power

open A372983.General A372983.Direct

variable {b : ℕ → ℕ} {C S : ℕ}

def threeTime (C S : ℕ) := start C S + 6*S

def pairBase (C S : ℕ) := start C S + threeTime C ((cutoff C S)^3)

def pairTime (C S : ℕ) := pairBase C S + 6*S

def fill (Q R : ℕ) := R + Q*(R+1)*(R+1)

def gapTime (C Q R : ℕ) := pairTime C (R*(R+R)) + threeTime C (R*R*fill Q R)

theorem no_three_aux (h : Law b) (hc : Bound b C) (k n : ℕ)
    (ht : start C S + 6*k ≤ n) (ho : b (n-2) ≤ k)
    (h1 : b (n-2)*b (n-2)*b (n-1) ≤ S)
    (h2 : b (n-2)*b (n-2)*b n ≤ S) : False := by
  induction k generalizing n with
  | zero => have := h.pos (n-2); omega
  | succ k ih =>
    let x := n-11
    have he : n=x+11 := by unfold x;unfold start at ht;omega
    rw [he,show x+11-2=x+9 by omega] at ho h1 h2
    rw [show x+11-1=x+10 by omega] at h1
    obtain ⟨hd,h4,h5⟩ := triple_weight h hc (show start C S ≤ x+11 by omega) h1 h2
    exact ih (x+5) (by omega) (by rw [show x+5-2=x+3 by omega];omega) h4 h5

theorem no_three (h : Law b) (hc : Bound b C) (n : ℕ)
    (ht : threeTime C S ≤ n)
    (h1 : b (n-2)*b (n-2)*b (n-1) ≤ S)
    (h2 : b (n-2)*b (n-2)*b n ≤ S) : False :=
  no_three_aux h hc S n ht (factors (h.pos _) (h.pos _) h1 h2).1 h1 h2

theorem no_pair_aux (h : Law b) (hc : Bound b C) (k n : ℕ)
    (ht : pairBase C S + 6*k ≤ n) (ho : b (n-1) ≤ k)
    (h1 : b (n-1)*(b (n-1)+b n) ≤ S) : False := by
  induction k generalizing n with
  | zero => have := h.pos (n-1); omega
  | succ k ih =>
    have hg : cutoff C S ≤ b (n-2) := by
      by_contra! h'
      have hs : b (n-1)+b n ≤ S := by
        have := Nat.mul_le_mul_right (b (n-1)+b n) (h.pos (n-1))
        omega
      have hh := cutoff_ge hc.pos S
      have hy : threeTime C ((cutoff C S)^3) ≤ n := by unfold pairBase at ht;omega
      have hp : b (n-2)*b (n-2) ≤ cutoff C S * cutoff C S := Nat.mul_le_mul h'.le h'.le
      apply no_three h hc n hy
      · rw [pow_succ,sq]; exact Nat.mul_le_mul hp (by omega)
      · rw [pow_succ,sq]; exact Nat.mul_le_mul hp (by omega)
    let x := n-11
    have he : n=x+11 := by unfold x;unfold pairBase start at ht;omega
    rw [he,show x+11-2=x+9 by omega] at hg
    rw [he,show x+11-1=x+10 by omega] at ho h1
    have hl : start C S ≤ x+11 := by unfold pairBase at ht; omega
    obtain ⟨hd,h4⟩ := pair_weight h hc hl hg h1
    exact ih (x+5) (by omega) (by rw [show x+5-1=x+4 by omega];omega) h4

theorem no_pair (h : Law b) (hc : Bound b C) (n : ℕ)
    (ht : pairTime C S ≤ n) (h1 : b (n-1)*(b (n-1)+b n) ≤ S) : False := by
  have hs : b (n-1) ≤ S := by
    have := Nat.mul_le_mul_right (b (n-1)+b n) (h.pos (n-1))
    omega
  exact no_pair_aux h hc S n ht hs h1

theorem apart (h : Law b) (hc : Bound b C) (i d R : ℕ) (hd : d=1 ∨ d=2)
    (hi : gapTime C (initialCap b) R ≤ i+1) (ha : b (i+1) ≤ R)
    (hb : b (i+1+d) ≤ R) : False := by
  unfold gapTime at hi
  rcases hd with rfl|rfl
  · have ht : pairTime C (R*(R+R)) ≤ i+2 := by omega
    apply no_pair h hc (i+2) ht
    exact Nat.mul_le_mul ha (Nat.add_le_add ha hb)
  · have ht : threeTime C (R*R*fill (initialCap b) R) ≤ i+3 := by omega
    have hu : b (i+2) ≤ fill (initialCap b) R := by
      have := middle_bound h i R ha hb
      unfold fill
      omega
    have hz : R ≤ fill (initialCap b) R := by unfold fill;omega
    exact no_three h hc (i+3) ht (Nat.mul_le_mul (Nat.mul_le_mul ha ha) hu)
      (Nat.mul_le_mul (Nat.mul_le_mul ha ha) (hb.trans hz))



end A372983.Power
