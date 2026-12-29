import A372983CDF
import A372983Cumulative

/-! Vom gemessenen Mittelwert von phi(a_n - sqrt n) zum Grenzwert L. -/

namespace A372983.Distribution
open A372983 A372983.Family MeasureTheory Set Filter Topology

/-- Die reelle Abweichung. -/
noncomputable def D (f : ℕ → ℕ) (n : ℕ) : ℝ := (f n : ℝ) - √(n:ℝ)

open Classical in
theorem summe_schicht (f : ℕ → ℕ) (a b : ℝ) (N : ℕ) :
    IntegrableOn (fun t => (a+b*t)*(((Finset.Icc 1 N).filter fun n => D f n ≤ t).card : ℝ))
      (Ioc (-3) 4) ∧
    ∫ t in Ioc (-3:ℝ) 4, (a+b*t)*(((Finset.Icc 1 N).filter fun n => D f n ≤ t).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, (phi a b 4 - phi a b (max (-3) (min 4 (D f n)))) := by
  have e : (fun t => (a+b*t)*(((Finset.Icc 1 N).filter fun n => D f n ≤ t).card : ℝ)) =
      fun t => ∑ n ∈ Finset.Icc 1 N, (Ici (D f n)).indicator (fun t => a+b*t) t := by
    funext t
    have h : ∑ n ∈ Finset.Icc 1 N, (Ici (D f n)).indicator (fun t => a+b*t) t =
        ∑ n ∈ Finset.Icc 1 N, if D f n ≤ t then a+b*t else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : D f n ≤ t
      · rw [indicator_of_mem (mem_Ici.mpr h), if_pos h]
      · rw [indicator_of_notMem (fun h' => h (mem_Ici.mp h')), if_neg h]
    rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hi : ∀ n ∈ Finset.Icc 1 N, Integrable ((Ici (D f n)).indicator fun t => a+b*t)
      (volume.restrict (Ioc (-3:ℝ) 4)) := by
    intro n _
    refine Integrable.indicator ?_ measurableSet_Ici
    exact Continuous.integrableOn_Ioc (by fun_prop)
  rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun n _ => schicht a b _

open Classical in
theorem psi_mittel {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i) (a b : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, phi a b (max (-3) (min 4 (D f n))))/N - L i a b| ≤
      7*((|a|+4*|b|)*2300)/√(N:ℝ) := by
  obtain ⟨h1,h2⟩ := summe_schicht f a b N
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hG : IntegrableOn (fun t => (a+b*t)*G i t) (Ioc (-3) 4) := by
    have := G_stetig i
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have e : (∑ n ∈ Finset.Icc 1 N, phi a b (max (-3) (min 4 (D f n))))/N - L i a b =
      ∫ t in Ioc (-3:ℝ) 4, (a+b*t)*(G i t -
        (((Finset.Icc 1 N).filter fun n => D f n ≤ t).card : ℝ)/N) := by
    have e1 : ∑ n ∈ Finset.Icc 1 N, phi a b (max (-3) (min 4 (D f n))) = N*phi a b 4 -
        ∫ t in Ioc (-3:ℝ) 4, (a+b*t)*(((Finset.Icc 1 N).filter fun n => D f n ≤ t).card : ℝ) := by
      rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        Nat.add_sub_cancel]
      ring
    have e2 : (fun t => (a+b*t)*(G i t -
        (((Finset.Icc 1 N).filter fun n => D f n ≤ t).card : ℝ)/N)) =
        fun t => (a+b*t)*G i t - (1/(N:ℝ))*((a+b*t)*
          (((Finset.Icc 1 N).filter fun n => D f n ≤ t).card : ℝ)) := by
      funext t
      ring
    rw [e1, L, e2, integral_sub hG (h1.const_mul _), integral_const_mul]
    field_simp
    ring
  rw [e, ← intervalIntegral.integral_of_le (by norm_num)]
  have hb : ∀ t ∈ uIoc (-3:ℝ) 4, ‖(a+b*t)*(G i t -
      (((Finset.Icc 1 N).filter fun n => D f n ≤ t).card : ℝ)/N)‖ ≤
      (|a|+4*|b|)*(2300/√(N:ℝ)) := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have v := verteilung hr hi t hN
    rw [dichte_integral, abs_sub_comm] at v
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ v (abs_nonneg _) (by positivity)
    have h4 : |t| ≤ 4 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    calc |a+b*t| ≤ |a| + |b*t| := abs_add_le _ _
      _ = |a| + |b| * |t| := by rw [abs_mul]
      _ ≤ |a| + 4*|b| := by nlinarith [abs_nonneg b]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, show |(4:ℝ)-(-3)| = 7 by norm_num] at this
  exact this.trans (le_of_eq (by ring))

theorem D_grenzen {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i) {n : ℕ} (hn : 576 ≤ n) :
    -3 ≤ D f n ∧ D f n ≤ 4 := by
  obtain ⟨h1,h2,_⟩ := safe_from_phase hr hi hn
  have h1' : (Nat.sqrt n:ℝ) ≤ (f n:ℝ)+2 := by exact_mod_cast h1
  have h2' : (f n:ℝ) ≤ (Nat.sqrt n:ℝ)+4 := by exact_mod_cast h2
  have := Real.nat_sqrt_le_real_sqrt (a:=n)
  have := Real.real_sqrt_le_nat_sqrt_succ (a:=n)
  unfold D
  constructor <;> linarith

theorem mittel_phi {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i) (a b : ℝ) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, phi a b (D f n))/N) atTop (𝓝 (L i a b)) := by
  have h1 : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
      phi a b (max (-3) (min 4 (D f n))))/N) atTop (𝓝 (L i a b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hs : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop hs (a := 7*((|a|+4*|b|)*2300)))
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact psi_mittel hr hi a b hN
  let c : ℝ := ∑ n ∈ Finset.Icc 1 575, phi a b (D f n) -
    ∑ n ∈ Finset.Icc 1 575, phi a b (max (-3) (min 4 (D f n)))
  have key : ∀ N, 575 ≤ N → ∑ n ∈ Finset.Icc 1 N, phi a b (D f n) =
      ∑ n ∈ Finset.Icc 1 N, phi a b (max (-3) (min 4 (D f n))) + c := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => unfold c; ring
    | succ N hN ih =>
      obtain ⟨g1,g2⟩ := D_grenzen hr hi (n:=N+1) (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih,
        min_eq_right g2, max_eq_right g1]
      ring
  have hg := h1.add (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [add_zero] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_ge_atTop 575] with N hN
  rw [key N hN, add_div]



end A372983.Distribution
