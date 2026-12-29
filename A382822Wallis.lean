import A382822Walk
import Mathlib.Analysis.Real.Pi.Wallis

/-!
The Wallis product bounds give a quantitative elementary local estimate
and the asymptotic for A098482. All limits are along natural numbers.
-/

namespace A382822.Density
open A382822.Domino
open Filter Real
open scoped Real Topology
noncomputable section

/-- This choice makes the limit of scale n * B(n) / 2^n equal to 1/3. -/
def alpha : ℝ := √(π/6)

def scale (n : ℕ) : ℝ := √(n:ℝ) * alpha

theorem alpha_pos : 0 < alpha := by unfold alpha; positivity

theorem alpha_sq : alpha^2 = π/6 := Real.sq_sqrt (by positivity)

private theorem wallis_eq (j : ℕ) :
    Real.Wallis.W j * ((2*(j:ℝ)+1) * (central j)^2) = 1 := by
  have hc : (j.centralBinom:ℝ) * (j.factorial:ℝ) * (j.factorial:ℝ) =
      ((2*j).factorial:ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
    rw [show 2*j-j = j by omega] at h
    unfold Nat.centralBinom
    exact_mod_cast h
  have hp : (2:ℝ)^(4*j) = (4^j : ℝ)^2 := by
    rw [← pow_mul, show 4*j = 2*(j*2) by omega, pow_mul,
      show (2:ℝ)^2 = 4 by norm_num]
  have hp1 : 0 < (j.centralBinom:ℝ) := by exact_mod_cast j.centralBinom_pos
  have hp2 : 0 < (j.factorial:ℝ) := by exact_mod_cast j.factorial_pos
  rw [Real.Wallis.W_eq_factorial_ratio, central, hp, ← hc]
  field_simp

theorem wallis_bounds (j : ℕ) : 0 < alpha * central j ∧ alpha * central j ≤ 1 ∧
    3*(2*(j:ℝ))*(alpha * central j)^2 ≤ 1 ∧ 1 ≤ (3*(2*(j:ℝ))+3)*(alpha * central j)^2 := by
  have hp : 0 < central j := div_pos (by exact_mod_cast j.centralBinom_pos) (by positivity)
  have he := wallis_eq j
  have hw := Real.Wallis.W_le j
  have hw' := Real.Wallis.le_W j
  have h0 := mul_le_mul_of_nonneg_right hw (show 0 ≤ (2*(j:ℝ)+1) * (central j)^2 by positivity)
  have h1 := mul_le_mul_of_nonneg_right hw' (show 0 ≤ (2*(j:ℝ)+1) * (central j)^2 by positivity)
  rw [he] at h0 h1
  have hu : (2*(j:ℝ)+1)^2 * (π/2) * (central j)^2 ≤ 2*(j:ℝ)+2 := by
    field_simp at h1
    linarith
  have h2 : (2*(j:ℝ)+1)^2 * (alpha * central j)^2 * 3 ≤ 2*(j:ℝ)+2 := by
    rw [mul_pow alpha, alpha_sq]
    linarith
  have hlo : 1 ≤ (3*(2*(j:ℝ))+3)*(alpha * central j)^2 := by
    rw [mul_pow alpha, alpha_sq]
    linarith
  have hhi : 3*(2*(j:ℝ))*(alpha * central j)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(j:ℝ)+2 by positivity)
    nlinarith [sq_nonneg (alpha * central j)]
  have hs : alpha * central j ≤ 1 := by
    have h : 1 ≤ 2*(j:ℝ)+1 := by simp
    have hm := mul_le_mul_of_nonneg_right
      (show 2*(j:ℝ)+1 ≤ (2*(j:ℝ)+1)^2 by nlinarith) (sq_nonneg (alpha * central j))
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left
      (show 1 ≤ (alpha * central j)^2 by nlinarith) (show (0:ℝ) ≤ 2*(j:ℝ)+1 by positivity)
    nlinarith
  exact ⟨mul_pos alpha_pos hp, hs, hhi, hlo⟩


theorem mass_limit : Tendsto mass atTop (𝓝 (2/3:ℝ)) := by
  have ha := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (r:=(-1/2:ℝ)) (by norm_num)
  change Tendsto (fun n => mass n) atTop (𝓝 (2/3:ℝ))
  simp only [mass_eq]
  simpa only [mul_zero, add_zero] using
    ((ha.const_mul (1/3:ℝ)).const_add (2/3:ℝ))

theorem deviation_limit : Tendsto deviation atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(9/10:ℝ)) (by norm_num) (by norm_num))
      (fun n => abs_nonneg _) deviation_le

theorem evenPart_limit : Tendsto (fun n => walk n evenPart) atTop (𝓝 (1/3:ℝ)) := by
  have h := (mass_limit.add deviation_limit).div_const 2
  rw [show ((2:ℝ)/3+0)/2 = 1/3 by norm_num] at h
  exact h.congr (fun n => (evenPart_eq n).symm)

theorem estimate_balanced (n : ℕ) (hn : 0 < n) :
    |scale n * ((balanced n : ℝ) / 2^n) - walk n evenPart| ≤ 64/√(n:ℝ) :=
  estimate n _ _ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
    (Real.sq_sqrt (Nat.cast_nonneg _)) wallis_bounds

theorem sqrt_limit : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- Asymptotic for the balanced domino counts in convenient normalization. -/
theorem balanced_limit :
    Tendsto (fun n => scale n * ((balanced n : ℝ)/2^n)) atTop (𝓝 (1/3:ℝ)) := by
  have h : Tendsto (fun n => scale n * ((balanced n : ℝ) / 2^n) - walk n evenPart)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop sqrt_limit (a:=(64:ℝ)))
      (Eventually.of_forall (fun n => abs_nonneg _)) ?_
    exact (eventually_gt_atTop 0).mono fun n hn => estimate_balanced n hn
  simpa only [sub_add_cancel, zero_add] using h.add evenPart_limit

#print axioms balanced_limit

end

end A382822.Density
