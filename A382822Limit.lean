import A382822Interval
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
Arbitrary cutoffs, without selecting a subsequence of powers of two.
The proof squeezes the count between the masses of neighboring dyadic
prefixes. The normalized quantity at 0 is irrelevant to the limit.
-/

namespace A382822.Density
open A382822.Domino
open Filter Real
open scoped Real Topology
noncomputable section

/-- Number of fixed points in the closed interval [1,X]. -/
def F (X : ℕ) : ℕ := count (X+1)

/-- The normalized fixed point count in the statement. -/
def ratio (X : ℕ) : ℝ := (F X : ℝ) * √(6*π*Real.logb 2 (X:ℝ)) / (X:ℝ)

private def low (v n : ℕ) : ℝ :=
  (count (v*2^n) : ℝ) * √(6*π*(n:ℝ)) / (((v:ℝ)+1)*2^n)

private def high (v n : ℕ) : ℝ :=
  (count ((v+1)*2^n) : ℝ) * √(6*π*((n+(v+1):ℕ):ℝ)) / ((v:ℝ)*2^n)

private theorem standard_scale (n : ℕ) : √(6*π*(n:ℝ)) = 6 * scale n := by
  refine (Real.sqrt_eq_iff_eq_sq (by positivity)
    (mul_nonneg (by norm_num) (scale_nonneg n))).mpr ?_
  unfold scale
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), alpha_sq]
  ring

private theorem scale_shift (c : ℕ) :
    Tendsto (fun n => scale (n+c) / scale n) atTop (𝓝 1) := by
  have ha : Tendsto (fun n : ℕ => (c:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (ha.const_add 1).sqrt
  rw [add_zero, Real.sqrt_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold scale
  rw [mul_div_mul_right _ _ alpha_pos.ne', ← Real.sqrt_div (by positivity), Nat.cast_add,
    add_div, div_self h.ne']

private theorem low_limit (v : ℕ) : Tendsto (low v) atTop (𝓝 ((v:ℝ)/(v+1))) := by
  have h := prefix_mass v
  unfold HasMass at h
  have hh := (h.const_mul 6).div_const ((v:ℝ)+1)
  rw [show (6:ℝ)*(v/6) = v by ring] at hh
  refine hh.congr ?_
  intro n
  unfold units low
  rw [standard_scale]
  field_simp

private theorem high_limit (v : ℕ) :
    Tendsto (high v) atTop (𝓝 (((v:ℝ)+1)/v)) := by
  have h := prefix_mass (v+1)
  unfold HasMass at h
  have hh := (((scale_shift (v+1)).mul h).const_mul 6).div_const (v:ℝ)
  rw [one_mul, Nat.cast_add, Nat.cast_one, show (6:ℝ)*((v+1)/6) = v+1 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp := scale_pos hn
  unfold units high
  rw [standard_scale]
  calc
    _ = (count ((v+1)*2^n):ℝ) * (6*scale (n+(v+1))) / 2^n / v := by
      congr 1
      field_simp
    _ = _ := by ring

private theorem bracket {v n X : ℕ} (hv : 1 ≤ v)
    (hl : v*2^n ≤ X) (hu : X < (v+1)*2^n) :
    low v n ≤ ratio X ∧ ratio X ≤ high v n := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hl)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hl' : (v:ℝ)*2^n ≤ X := by exact_mod_cast hl
  have hu' : (X:ℝ) ≤ ((v:ℝ)+1)*2^n := by exact_mod_cast hu.le
  have h1 : (2:ℝ)^n ≤ X := by
    exact_mod_cast (Nat.le_mul_of_pos_left (2^n) hv).trans hl
  have h2 : (X:ℝ) ≤ 2^(n+(v+1)) := by
    rw [pow_add, mul_comm]
    exact hu'.trans (mul_le_mul_of_nonneg_right
      (show (v:ℝ)+1 ≤ 2^(v+1) by
        exact_mod_cast (Nat.lt_two_pow_self (n:=v+1)).le) (by positivity))
  have hb : (1:ℝ) < 2 := by norm_num
  have hg1 := Real.logb_le_logb_of_le hb (by positivity) h1
  have hg2 := Real.logb_le_logb_of_le hb hp h2
  rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] at hg1 hg2
  unfold low ratio high F
  constructor
  · apply div_le_div₀ (by positivity) _ hp hu'
    exact mul_le_mul (by exact_mod_cast count_mono (hl.trans (Nat.le_succ X)))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg1 (by positivity)))
      (by positivity) (by positivity)
  · apply div_le_div₀ (by positivity) _ (by positivity) hl'
    exact mul_le_mul (by exact_mod_cast count_mono (show X+1 ≤ (v+1)*2^n by omega))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg2 (by positivity)))
      (by positivity) (by positivity)


/-- An elementary dyadic bracket. The number of subintervals p can be
chosen first, independently of the size threshold N. -/
private theorem locate (p N X : ℕ) (hp : 0 < p) (hX : p*2^N ≤ X) :
    ∃ n ≥ N, ∃ v ∈ Finset.Ico p (2*p), v*2^n ≤ X ∧ X < (v+1)*2^n := by
  have hex : ∃ k : ℕ, X < p*2^k :=
    ⟨X, Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ hp)⟩
  have hhigh := Nat.find_spec hex
  have hN : N < Nat.find hex := by
    by_contra hn
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.find hex ≤ N by omega))
    omega
  obtain ⟨n, he⟩ : ∃ n, Nat.find hex = n+1 := ⟨Nat.find hex-1, by omega⟩
  have hlow : p*2^n ≤ X := le_of_not_gt (Nat.find_min hex (show n < Nat.find hex by omega))
  rw [he, pow_succ', ← Nat.mul_assoc, Nat.mul_comm p 2] at hhigh
  have hpos : 0 < 2^n := by positivity
  refine ⟨n, by omega, X/2^n, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Nat.div_mul_le_self X (2^n), ?_⟩
  · exact (Nat.le_div_iff_mul_le hpos).mpr hlow
  · exact (Nat.div_lt_iff_lt_mul hpos).mpr hhigh
  · exact (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)

private theorem at_precision (r s : ℝ) (hr : r < 1) (hs : 1 < s) :
    ∀ᶠ X in atTop, r < ratio X ∧ ratio X < s := by
  have ha : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨p, hp, hp₁, hp₂⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_order.mp ha).2 (1-r) (by linarith)).and
      ((tendsto_order.mp ha).2 (s-1) (by linarith)))).exists
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have h₁ := (div_lt_iff₀ hp').mp hp₁
  have h₂ := (div_lt_iff₀ hp').mp hp₂
  have hall : ∀ᶠ n in atTop, ∀ v ∈ Finset.Ico p (2*p), r < low v n ∧ high v n < s := by
    apply (eventually_all_finset _).mpr
    intro v hv
    have hv' : (p:ℝ) ≤ v := by exact_mod_cast (Finset.mem_Ico.mp hv).1
    have hvr : 0 < (v:ℝ) := hp'.trans_le hv'
    have hlow : r < (v:ℝ)/(v+1) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      have := mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ v+1 by linarith)
        (show 0 ≤ 1-r by linarith)
      linarith
    have hhigh : ((v:ℝ)+1)/v < s := by
      apply (div_lt_iff₀ hvr).mpr
      have := mul_le_mul_of_nonneg_left hv' (show 0 ≤ s-1 by linarith)
      linarith
    exact ((tendsto_order.mp (low_limit v)).1 r hlow).and
      ((tendsto_order.mp (high_limit v)).2 s hhigh)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  filter_upwards [eventually_ge_atTop (p*2^N)] with X hX
  obtain ⟨n, hn, v, hv, hl, hu⟩ := locate p N X hp hX
  have hb := bracket (hp.trans_le (Finset.mem_Ico.mp hv).1) hl hu
  have h := hN n hn v hv
  exact ⟨h.1.trans_le hb.1, hb.2.trans_lt h.2⟩

/-- The leading term for the number of fixed points of A382822 up to
and including an arbitrary integer X, with no restriction on X. -/
theorem density :
    Tendsto (fun X : ℕ => (F X : ℝ) * √(6*π*Real.logb 2 (X:ℝ)) / (X:ℝ))
      atTop (𝓝 1) := by
  change Tendsto ratio atTop (𝓝 1)
  exact tendsto_order.mpr
    ⟨fun r hr => (at_precision r 2 hr (by norm_num)).mono (fun _ h => h.1),
     fun s hs => (at_precision 0 s (by norm_num) hs).mono (fun _ h => h.2)⟩


/-- Connect the recursive count directly to the one-based OEIS indices. -/
theorem F_eq (X : ℕ) :
    F X = ((Finset.Icc 1 X).filter (fun i => oeis i = i)).card := by
  have ht (n : ℕ) : tally fixed n = ∑ i ∈ Finset.range n, fixed i := by
    induction n with
    | zero => simp [tally]
    | succ n ih => rw [tally, ih, Finset.sum_range_succ]
  have he : (Finset.range (X+1)).filter (fun i => 0 < i ∧ oeis i = i) =
      (Finset.Icc 1 X).filter (fun i => oeis i = i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [F, count, ht, ← he]
  unfold fixed
  rw [← Finset.sum_filter]
  simp

/-- The same normalization with a real cutoff. -/
private theorem density_real_aux :
    Tendsto (fun X : ℝ => (F ⌊X⌋₊ : ℝ) * √(6*π*Real.logb 2 X) / X)
      atTop (𝓝 1) := by
  have hf : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hr : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ) / x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have hr' : Tendsto (fun x : ℝ => ((⌊x⌋₊+1:ℕ):ℝ) / x) atTop (𝓝 1) := by
    have hh := hr.add (show Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hh
    refine hh.congr ?_
    intro x
    simp [add_div]
  have hd : Tendsto ratio atTop (𝓝 1) := density
  have hl := (hd.comp hf).mul hr
  have hu := (((tendsto_add_atTop_iff_nat 1).mpr hd).comp hf).mul hr'
  rw [one_mul] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hp : 0 < x := by linarith
    have hm : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (by simpa using hx) : 1 ≤ ⌊x⌋₊)
    have hg := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hm (Nat.floor_le hp.le)
    calc
      _ = (F ⌊x⌋₊:ℝ)*√(6*π*Real.logb 2 (⌊x⌋₊:ℝ))/x := by
        simp only [Function.comp_apply, ratio]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hg (by positivity))) (by positivity)) hp.le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hp : 0 < x := by linarith
    have hm : 0 < ((⌊x⌋₊+1:ℕ):ℝ) := by positivity
    have hg := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp
      (show x ≤ ((⌊x⌋₊+1:ℕ):ℝ) by simpa using (Nat.lt_floor_add_one x).le)
    have hv : (F ⌊x⌋₊:ℝ) ≤ (F (⌊x⌋₊+1):ℝ) := by
      unfold F
      exact_mod_cast count_mono (Nat.le_succ (⌊x⌋₊+1))
    calc
      _ ≤ (F (⌊x⌋₊+1):ℝ) * √(6*π*Real.logb 2 ((⌊x⌋₊+1:ℕ):ℝ))/x :=
        div_le_div_of_nonneg_right
          (mul_le_mul hv (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg (by positivity)))
            (by positivity) (by positivity)) hp.le
      _ = _ := by
        simp only [Function.comp_apply, ratio]
        field_simp

/-- Full fixed-point asymptotic directly in terms of the OEIS permutation.
Here the upper endpoint is included. This also covers nonintegral X. -/
theorem fixed_point_asymptotic :
    Tendsto (fun X : ℝ =>
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun i => oeis i = i)).card : ℝ) *
        √(6*π*Real.logb 2 X) / X) atTop (𝓝 1) := by
  simpa only [F_eq] using density_real_aux

#print axioms density
#print axioms F_eq
#print axioms fixed_point_asymptotic

end

end A382822.Density
