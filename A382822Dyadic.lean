import A382822Scale

/-!
Limit at powers of two. In addition every fixed color imbalance gives
the same asymptotic as zero imbalance. This fact will allow arbitrary
prefixes in the binary description of the fixed points.
-/

namespace A382822.Density
open A382822.Domino
open Filter Real
open scoped Real Topology
noncomputable section

private theorem color_sym (n : ℕ) (k : ℤ) : tiles n (-k) = tiles n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 => simp [tiles]
    | 1 => simp [tiles]
    | n+2 =>
      rw [tiles, tiles, ih (n+1) (by omega), show -k-1 = -(k+1) by omega,
        show -k+1 = -(k-1) by omega, ih n (by omega), ih n (by omega)]
      omega

private theorem nonnegative_tiles (j : ℕ) :
    HasMass (fun n => tiles n (j:ℤ)) (1/3) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact balanced_mass
    | 1 =>
      have he : ∀ n : ℕ, balanced (n+1+1) = balanced (n+1) + 2 * tiles n 1 := by
        intro n
        unfold balanced
        rw [tiles, show (0:ℤ)-1 = -1 by decide, show (0:ℤ)+1 = 1 by decide, color_sym]
        omega
      have hh := balanced_mass.shift.shift.rest
        (r:=fun n => 2 * tiles n 1) balanced_mass.shift he
      have h := hh.undouble (f:=fun n => tiles n 1)
      norm_num at h ⊢
      exact h
    | j+2 =>
      have hj := ih (j+1) (by omega)
      have hk := ih j (by omega)
      have hh := hj.shift.shift.rest (r:=fun n => tiles n ((j+2:ℕ):ℤ)) (hj.shift.add hk)
        (by
          intro n
          rw [tiles, show ((j+1:ℕ):ℤ)-1 = j by omega,
            show ((j+1:ℕ):ℤ)+1 = ((j+2:ℕ):ℤ) by omega])
      norm_num at hh
      exact hh

theorem tiles_mass (k : ℤ) : HasMass (fun n => tiles n k) (1/3) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j:ℤ) := ⟨k.toNat, by omega⟩
    exact nonnegative_tiles j
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j:ℤ) := ⟨(-k).toNat, by omega⟩
    exact (nonnegative_tiles j).congr (fun n => (color_sym n j).symm)

theorem dyadic_mass : HasMass fixedBelow (1/6) := by
  have hh := (balanced_mass.shift.shift.add (balanced_mass.shift.times 2)).add (constant_limit 5)
  have he := hh.congr (g:=fun n => 2*fixedBelow (n+3)) (by
    intro n
    have := fixed_point_count (n+3) (by omega)
    rw [show n+3-1 = n+1+1 by omega, show n+3-2 = n+1 by omega] at this
    exact this.symm)
  have h := he.undouble (f:=fun n => fixedBelow (n+3))
  have h1 := h.half (f:=fun n => fixedBelow (n+2))
  have h2 := h1.half (f:=fun n => fixedBelow (n+1))
  have h3 := h2.half (f:=fixedBelow)
  norm_num at h3
  exact h3

/-- 2^N / sqrt(6 pi N) is the leading term below 2^N. -/
theorem dyadic_limit :
    Tendsto (fun n => (fixedBelow n : ℝ) * √(6*π*(n:ℝ)) / 2^n) atTop (𝓝 1) := by
  have h : Tendsto (fun n => units n (fixedBelow n)) atTop (𝓝 (1/6:ℝ)) := dyadic_mass
  have hh := h.const_mul 6
  rw [show (6:ℝ)*(1/6) = 1 by norm_num] at hh
  refine hh.congr ?_
  intro n
  have he : √(6*π*(n:ℝ)) = 6 * scale n := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity)
      (mul_nonneg (by norm_num) (scale_nonneg n))).mpr ?_
    unfold scale
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), alpha_sq]
    ring
  rw [he, units]
  ring

#print axioms tiles_mass
#print axioms dyadic_limit

end

end A382822.Density
