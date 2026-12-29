import A372983Cumulative
import Mathlib.Algebra.BigOperators.Field

/-! Der Grenzwert L, ausgerechnet aus den Tafeln A und B. -/

namespace A372983.Distribution
open MeasureTheory Set

/-- 12*288-faches zweites Moment der Stufendichte. -/
def M2 (i : Fin 8) : ℤ := ∑ k ∈ Finset.range 7,
  ((gA i k:ℤ)*(12*((k:ℤ)-2)^2-6*((k:ℤ)-2)+1) + (gB i k:ℤ)*(12*((k:ℤ)-2)^2-18*((k:ℤ)-2)+7))

theorem M0_wert : ∀ i : Fin 8, ∑ k ∈ Finset.range 7, ((gA i k:ℤ) + gB i k) = 288 := by
  decide +kernel
theorem M1_wert : ∀ i : Fin 8, ∑ k ∈ Finset.range 7,
    ((gA i k:ℤ)*(4*((k:ℤ)-2)-1) + (gB i k:ℤ)*(4*((k:ℤ)-2)-3)) = 288 := by decide +kernel
theorem M2_wert : ∀ i : Fin 8, M2 i =
    (match i.val with | 0 | 1 | 2 | 3 => 5640 | 4 | 5 => 5760 | 6 => 4944 | _ => 5232) := by
  decide +kernel

theorem L_wert (i : Fin 8) (a b : ℝ) : L i a b = a/4 + b/2*((M2 i : ℝ)/3456) := by
  have hk := klemm_stetig
  have e : (fun t => (a+b*t)*G i t) = fun t => ∑ k ∈ Finset.range 7,
      ((gA i k:ℝ)/288*((a+b*t)*c1 k t) + (gB i k:ℝ)/288*((a+b*t)*c2 k t)) := by
    funext t
    unfold G gew
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have ic1 (k : ℕ) : IntegrableOn (fun t => (a+b*t)*c1 k t) (Ioc (-3) 4) :=
    Continuous.integrableOn_Ioc (by unfold c1; fun_prop)
  have ic2 (k : ℕ) : IntegrableOn (fun t => (a+b*t)*c2 k t) (Ioc (-3) 4) :=
    Continuous.integrableOn_Ioc (by unfold c2; fun_prop)
  have hI : ∀ k ∈ Finset.range 7, Integrable (fun t =>
      (gA i k:ℝ)/288*((a+b*t)*c1 k t) + (gB i k:ℝ)/288*((a+b*t)*c2 k t))
      (volume.restrict (Ioc (-3:ℝ) 4)) :=
    fun k _ => ((ic1 k).const_mul _).add ((ic2 k).const_mul _)
  have r : ∀ k ∈ Finset.range 7, ∫ t in Ioc (-3:ℝ) 4,
      ((gA i k:ℝ)/288*((a+b*t)*c1 k t) + (gB i k:ℝ)/288*((a+b*t)*c2 k t)) =
      (gA i k:ℝ)/288*(a*(17/4-((k:ℝ)-2)) + b/2*(16-(((k:ℝ)-2)^2-((k:ℝ)-2)/2+1/12))) +
      (gB i k:ℝ)/288*(a*(17/4-((k:ℝ)-2-1/2)) +
        b/2*(16-(((k:ℝ)-2-1/2)^2-((k:ℝ)-2-1/2)/2+1/12))) := by
    intro k hk
    have h6 : (k:ℝ) ≤ 6 := by exact_mod_cast (show k ≤ 6 by have := Finset.mem_range.mp hk; omega)
    have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [integral_add ((ic1 k).const_mul _) ((ic2 k).const_mul _), integral_const_mul,
      integral_const_mul]
    congr 2
    · exact rampe a b ((k:ℝ)-2) (by linarith) (by linarith)
    · rw [← rampe a b ((k:ℝ)-2-1/2) (by linarith) (by linarith)]
      unfold c2
      simp only [show ∀ t : ℝ, 2-2*((k:ℝ)-2-t) = 1-2*((k:ℝ)-2-1/2-t) from fun t => by ring]
  have m0 : ∑ k ∈ Finset.range 7, ((gA i k:ℝ) + gB i k) = 288 := by exact_mod_cast M0_wert i
  have m1 : ∑ k ∈ Finset.range 7,
      ((gA i k:ℝ)*(4*((k:ℝ)-2)-1) + (gB i k:ℝ)*(4*((k:ℝ)-2)-3)) = 288 := by
    exact_mod_cast M1_wert i
  have m2 : (M2 i:ℝ) = ∑ k ∈ Finset.range 7,
      ((gA i k:ℝ)*(12*((k:ℝ)-2)^2-6*((k:ℝ)-2)+1) +
        (gB i k:ℝ)*(12*((k:ℝ)-2)^2-18*((k:ℝ)-2)+7)) := by
    unfold M2
    push_cast
    rfl
  unfold L phi
  rw [e, integral_finsetSum _ hI, Finset.sum_congr rfl r, m2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at m0 m1 ⊢
  push_cast at m1 ⊢
  linear_combination (-(4*a+8*b)/288)*m0 + (a/1152)*m1



end A372983.Distribution
