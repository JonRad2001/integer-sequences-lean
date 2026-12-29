import A372983Totals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Zwei Integrale fuer die Momente: die Schichtformel und das Integral einer Rampe. -/

namespace A372983.Distribution
open MeasureTheory Set

/-- Stammfunktion von a + b x. Fuer (a,b) = (1,0) ist das x, fuer (0,2) ist es x^2. -/
noncomputable def phi (a b x : ℝ) : ℝ := a*x + b*x^2/2

theorem phi_ableitung (a b x : ℝ) : HasDerivAt (phi a b) (a+b*x) x := by
  have h := ((hasDerivAt_id x).const_mul a).add
    (((hasDerivAt_pow 2 x).const_mul b).div_const 2)
  exact h.congr_deriv (by norm_num; ring)

theorem int_ab (a b u v : ℝ) (h : u ≤ v) :
    ∫ t in Ioc u v, (a+b*t) = phi a b v - phi a b u := by
  rw [← intervalIntegral.integral_of_le h]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => phi_ableitung a b t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Schichtformel: ein Wert x, auf [-3,4] begrenzt, als Integral ueber die Schwelle t. -/
theorem schicht (a b x : ℝ) :
    ∫ t in Ioc (-3:ℝ) 4, (Ici x).indicator (fun t => a+b*t) t =
      phi a b 4 - phi a b (max (-3) (min 4 x)) := by
  rw [setIntegral_indicator measurableSet_Ici]
  rcases le_or_gt x (-3) with h | h
  · have e : Ioc (-3:ℝ) 4 ∩ Ici x = Ioc (-3) 4 :=
      inter_eq_left.mpr fun t ht => h.trans ht.1.le
    rw [e, min_eq_right (by linarith), max_eq_left h]
    exact int_ab a b _ _ (by norm_num)
  rcases le_or_gt x 4 with h' | h'
  · have e : Ioc (-3:ℝ) 4 ∩ Ici x = Icc x 4 := by
      ext t
      exact ⟨fun ⟨h1,h2⟩ => ⟨h2,h1.2⟩, fun ⟨h1,h2⟩ => ⟨⟨h.trans_le h1,h2⟩,h1⟩⟩
    rw [e, min_eq_right h', max_eq_right h.le, integral_Icc_eq_integral_Ioc]
    exact int_ab a b _ _ h'
  · have e : Ioc (-3:ℝ) 4 ∩ Ici x = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun h1 => h1.2.trans_lt h'
    rw [e, min_eq_left h'.le, max_eq_right (by norm_num)]
    simp

theorem klemm_stetig : Continuous klemm := by
  unfold klemm
  fun_prop

/-- Die Rampe steigt auf [e-1/2, e] von 0 auf 1. -/
theorem rampe (a b e : ℝ) (h1 : -5/2 ≤ e) (h2 : e ≤ 4) :
    ∫ t in Ioc (-3:ℝ) 4, (a+b*t)*klemm (1-2*(e-t)) =
      a*(17/4-e) + b/2*(16-(e^2-e/2+1/12)) := by
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  have hc : Continuous fun t => (a+b*t)*klemm (1-2*(e-t)) := by
    have := klemm_stetig
    fun_prop
  have hi (u v : ℝ) := hc.intervalIntegrable (μ := volume) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-3) (e-1/2)) (hi (e-1/2) 4),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (e-1/2) e) (hi e 4)]
  have i1 : ∫ t in (-3:ℝ)..(e-1/2), (a+b*t)*klemm (1-2*(e-t)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      show (a+b*t)*klemm (1-2*(e-t)) = 0
      rw [klemm_null (by linarith [ht.2]), mul_zero]
  have i2 : ∫ t in (e-1/2)..e, (a+b*t)*klemm (1-2*(e-t)) =
      (a*e^2+a*(1-2*e)*e+2*b/3*e^3+b*(1-2*e)*e^2/2) -
      (a*(e-1/2)^2+a*(1-2*e)*(e-1/2)+2*b/3*(e-1/2)^3+b*(1-2*e)*(e-1/2)^2/2) := by
    rw [intervalIntegral.integral_congr (g := fun t => (a+b*t)*(1-2*(e-t)))]
    · refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => a*t^2+a*(1-2*e)*t+2*b/3*t^3+b*(1-2*e)*t^2/2) (fun t _ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h := ((((hasDerivAt_pow 2 t).const_mul a).add
        ((hasDerivAt_id t).const_mul (a*(1-2*e)))).add
        ((hasDerivAt_pow 3 t).const_mul (2*b/3))).add
        (((hasDerivAt_pow 2 t).const_mul (b*(1-2*e))).div_const 2)
      exact h.congr_deriv (by norm_num; ring)
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      show (a+b*t)*klemm (1-2*(e-t)) = (a+b*t)*(1-2*(e-t))
      rw [klemm_mitte (by linarith [ht.1]) (by linarith [ht.2])]
  have i3 : ∫ t in e..4, (a+b*t)*klemm (1-2*(e-t)) = phi a b 4 - phi a b e := by
    rw [intervalIntegral.integral_congr (g := fun t => a+b*t)]
    · rw [intervalIntegral.integral_of_le h2]
      exact int_ab a b _ _ h2
    · intro t ht
      rw [uIcc_of_le h2] at ht
      show (a+b*t)*klemm (1-2*(e-t)) = a+b*t
      rw [klemm_eins (by linarith [ht.1]), mul_one]
  rw [i1, i2, i3]
  unfold phi
  ring

/-- Die Grenzverteilungsfunktion und der daraus gebildete Mittelwert von phi. -/
noncomputable def G (i : Fin 8) (t : ℝ) : ℝ := (∑ k ∈ Finset.range 7, gew i k t)/288

theorem G_stetig (i : Fin 8) : Continuous (G i) := by
  unfold G gew c1 c2
  have := klemm_stetig
  fun_prop

noncomputable def L (i : Fin 8) (a b : ℝ) : ℝ :=
  phi a b 4 - ∫ t in Ioc (-3:ℝ) 4, (a+b*t)*G i t




end A372983.Distribution
