import A382822Prefix
import A382822Dyadic

/-!
Arbitrary but fixed binary prefixes. A lower bound follows from the
digit recurrences using only nonnegativity. The exact mass at a power
of two then gives equality simultaneously on all intervals of a
fixed dyadic partition.
-/

namespace A382822.Density
open A382822.Domino
open Filter Real
open scoped Real Topology
noncomputable section

theorem middle_mass (v : ℕ) (r : ℤ) :
    HasMass (fun n => U v (n+1) 1 r) (1/3) := by
  have ht := tiles_mass (center v r)
  have he := (ht.shiftBy (extra v)).rest (r:=fun n => U v (n+1) 1 r)
    (ht.times (extra v)) (by intro n; rw [Nat.add_comm (extra v * _), middle])
  have hc : (2:ℝ)^(extra v) * (1/3) - extra v * (1/3) = 1/3 := by
    unfold extra
    split <;> norm_num
  rw [hc] at he
  exact he

private theorem outer_lower (v j : ℕ) (hj : j = 0 ∨ j = 2) (r : ℤ) :
    HasLower (fun n => U v n j r) (1/6) := by
  have h := amplify (fun _ n => U v (n+1) j r) (fun _ n => U v (n+1) 1 r)
    (1/3:ℝ) (by
      intro _ n
      rcases hj with rfl | rfl
      · exact u0 v (n+1) r
      · exact u2 v (n+1) r) (fun _ => (middle_mass v r).lower) 0
  rw [show (1:ℝ)/6 = (1/3)/2 by norm_num]
  exact HasLower.half (f:=fun n => U v n j r) h

theorem contribution_lower (v u : ℕ) : HasLower (contribution v u) (1/3) := by
  unfold contribution
  rw [show (1:ℝ)/3 = 1/6+1/6 by norm_num]
  exact (outer_lower v 0 (Or.inl rfl) _).add (outer_lower v 2 (Or.inr rfl) _)

theorem box_lower (v : ℕ) : HasLower (fun n => box v n fixed) (1/6) := by
  have h := amplify (H v) (contribution v) (1/3) (peel v) (contribution_lower v) 0
  rw [show (1:ℝ)/6 = (1/3)/2 by norm_num]
  exact HasLower.half (f:=fun n => box v n fixed) (h.mono (even_box v))

theorem prefix_lower (v : ℕ) : HasLower (fun n => count (v*2^n)) ((v:ℝ)/6) := by
  induction v with
  | zero =>
    rw [Nat.cast_zero, zero_div]
    exact lower_zero _
  | succ v ih =>
    rw [Nat.cast_succ, add_div]
    exact (ih.add (box_lower v)).congr (fun n => (count_split v n).symm)

theorem prefix_mass (v : ℕ) : HasMass (fun n => count (v*2^n)) ((v:ℝ)/6) := by
  have descend : ∀ r m : ℕ, m+r=2^v → HasMass (fun n => count (m*2^n)) ((m:ℝ)/6) := by
    intro r
    induction r with
    | zero =>
      intro m hm
      rw [Nat.add_zero] at hm
      subst m
      rw [Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^v/6 = 2^v*(1/6) by ring]
      exact (dyadic_mass.shiftBy v).congr (by
        intro n
        unfold fixedBelow count
        rw [pow_add, Nat.mul_comm])
    | succ r ih =>
      intro m hm
      have hh := ih (m+1) (by omega)
      rw [Nat.cast_add, Nat.cast_one, add_div] at hh
      exact lower_partition (hh.congr (count_split m)) (prefix_lower m) (box_lower m)
  have hv : v < 2^v := Nat.lt_two_pow_self
  exact descend (2^v-v) v (by omega)

theorem box_mass (v : ℕ) : HasMass (fun n => box v n fixed) (1/6) := by
  have hh := (prefix_mass (v+1)).rest (r:=fun n => box v n fixed) (prefix_mass v)
    (count_split v)
  rw [Nat.cast_add, Nat.cast_one, show ((v:ℝ)+1)/6-v/6 = 1/6 by ring] at hh
  exact hh

#print axioms prefix_mass
#print axioms box_mass

end

end A382822.Density
