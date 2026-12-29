import A382822Wallis

/-!
Limit calculus for counts in intervals of width 2^n, normalized by
scale n = sqrt(pi*n/6). This keeps all constants in the proof rational.
-/

namespace A382822.Density
open A382822.Domino
open Filter Real
open scoped Real Topology
noncomputable section

def units (n x : ℕ) : ℝ := scale n * ((x:ℝ)/2^n)

def HasMass (f : ℕ → ℕ) (c : ℝ) : Prop :=
  Tendsto (fun n => units n (f n)) atTop (𝓝 c)

theorem scale_pos {n : ℕ} (h : 0 < n) : 0 < scale n :=
  mul_pos (by positivity) alpha_pos

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  mul_nonneg (Real.sqrt_nonneg _) alpha_pos.le

theorem scale_mono {n m : ℕ} (h : n ≤ m) : scale n ≤ scale m :=
  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast h)) alpha_pos.le

theorem units_nonneg (n x : ℕ) : 0 ≤ units n x :=
  mul_nonneg (scale_nonneg n) (by positivity)

theorem units_mono {x y : ℕ} (h : x ≤ y) (n : ℕ) : units n x ≤ units n y :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))
    (scale_nonneg n)

theorem units_add (n x y : ℕ) : units n (x+y) = units n x + units n y := by
  simp only [units, Nat.cast_add, add_div, mul_add]

theorem units_mul (n x y : ℕ) : units n (x*y) = x*units n y := by
  simp only [units, Nat.cast_mul]
  ring

theorem units_lower (n x : ℕ) : units n x / 2 ≤ units (n+1) x := by
  unfold units
  rw [pow_succ, ← div_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (scale_mono (Nat.le_succ n)) (by positivity)

theorem scale_ratio : Tendsto (fun n => scale (n+1) / scale n) atTop (𝓝 1) := by
  have ha : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (ha.const_add 1).sqrt
  rw [add_zero, Real.sqrt_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold scale
  rw [mul_div_mul_right _ _ alpha_pos.ne', ← Real.sqrt_div (by positivity), Nat.cast_add,
    Nat.cast_one, add_div, div_self h.ne']

theorem HasMass.congr {f g : ℕ → ℕ} {c : ℝ} (h : HasMass f c)
    (e : ∀ n, f n = g n) : HasMass g c := by rw [← funext e]; exact h

theorem HasMass.add {f g : ℕ → ℕ} {c d : ℝ} (h : HasMass f c) (k : HasMass g d) :
    HasMass (fun n => f n + g n) (c+d) := by
  unfold HasMass at *
  simp only [units_add]
  exact h.add k

theorem HasMass.times {f : ℕ → ℕ} {c : ℝ} (h : HasMass f c) (k : ℕ) :
    HasMass (fun n => k*f n) (k*c) := by
  unfold HasMass at *
  simp only [units_mul]
  exact h.const_mul _

theorem HasMass.rest {f g r : ℕ → ℕ} {c d : ℝ} (h : HasMass f c) (k : HasMass g d)
    (e : ∀ n, f n = g n + r n) : HasMass r (c-d) := by
  unfold HasMass at *
  refine (h.sub k).congr ?_
  intro n
  rw [e, units_add, add_sub_cancel_left]

theorem HasMass.half {f : ℕ → ℕ} {c : ℝ} (h : HasMass (fun n => f (n+1)) c) :
    HasMass f (c/2) := by
  unfold HasMass at *
  rw [← tendsto_add_atTop_iff_nat 1]
  have hh := (scale_ratio.mul h).div_const 2
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp := scale_pos hn
  unfold units
  rw [pow_succ]
  field_simp

theorem HasMass.shift {f : ℕ → ℕ} {c : ℝ} (h : HasMass f c) :
    HasMass (fun n => f (n+1)) (2*c) := by
  unfold HasMass at *
  rw [← tendsto_add_atTop_iff_nat 1] at h
  have hh := (h.div scale_ratio (by norm_num)).const_mul 2
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp := scale_pos hn
  have hp' := scale_pos (show 0 < n+1 by omega)
  rw [Pi.div_apply]
  unfold units
  rw [pow_succ]
  field_simp

theorem HasMass.shiftBy {f : ℕ → ℕ} {c : ℝ} (h : HasMass f c) (k : ℕ) :
    HasMass (fun n => f (n+k)) ((2:ℝ)^k*c) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ih.shift.congr (by intro n; rw [show n+1+k=n+k.succ by omega])

theorem unit_limit : HasMass (fun _ => 1) 0 := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (r:=(2:ℝ)) (by norm_num)).const_mul alpha
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun n => units_nonneg _ _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : √(n:ℝ) ≤ n := by
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  unfold units scale
  rw [Nat.cast_one, pow_one]
  calc
    _ = alpha * (√(n:ℝ) / 2^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by positivity))
      alpha_pos.le

theorem constant_limit (k : ℕ) : HasMass (fun _ => k) 0 := by
  simpa using unit_limit.times k

theorem balanced_mass : HasMass balanced (1/3) := balanced_limit


theorem HasMass.undouble {f : ℕ → ℕ} {c : ℝ} (h : HasMass (fun n => 2 * f n) c) :
    HasMass f (c/2) := by
  unfold HasMass at *
  refine (h.div_const 2).congr ?_
  intro n
  rw [units_mul]
  push_cast
  ring

/-- An asymptotic lower bound, sufficient for covering an interval by
a fixed number of subintervals whose total mass is already known. -/
def HasLower (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ r < c, ∀ᶠ n in atTop, r ≤ units n (f n)

theorem HasMass.lower {f : ℕ → ℕ} {c : ℝ} (h : HasMass f c) : HasLower f c := by
  intro r hr
  exact ((tendsto_order.mp h).1 r hr).mono (fun _ hn => le_of_lt hn)

theorem lower_zero (f : ℕ → ℕ) : HasLower f 0 := by
  intro r hr
  exact Eventually.of_forall (fun n => hr.le.trans (units_nonneg n (f n)))

theorem HasLower.congr {f g : ℕ → ℕ} {c : ℝ} (h : HasLower f c)
    (e : ∀ n, f n = g n) : HasLower g c := by rw [← funext e]; exact h

theorem HasLower.mono {f g : ℕ → ℕ} {c : ℝ} (h : HasLower f c)
    (e : ∀ n, f n ≤ g n) : HasLower g c := by
  intro r hr
  exact (h r hr).mono (fun n hn => hn.trans (units_mono (e n) n))

theorem HasLower.add {f g : ℕ → ℕ} {c d : ℝ} (h : HasLower f c) (k : HasLower g d) :
    HasLower (fun n => f n + g n) (c+d) := by
  intro r hr
  filter_upwards [h ((r+c-d)/2) (by linarith), k ((r+d-c)/2) (by linarith)] with n hn hm
  rw [units_add]
  linarith

theorem HasLower.half {f : ℕ → ℕ} {c : ℝ} (h : HasLower (fun n => f (n+1)) c) :
    HasLower f (c/2) := by
  intro r hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (2*r) (by linarith))
  refine eventually_atTop.2 ⟨N+1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
  have hh := hN m (by omega)
  linarith [units_lower m (f (m+1))]

/-- Iteration of one low-bit split recovers the full lower bound.
Each additional split halves the remaining deficit. -/
theorem amplify (f g : ℕ → ℕ → ℕ) (c : ℝ)
    (he : ∀ u n, f u (n+1) = f (u+1) n + g u n) (hg : ∀ u, HasLower (g u) c) :
    ∀ u, HasLower (f u) c := by
  have approximants : ∀ k u : ℕ, HasLower (f u) (c-c*(1/2:ℝ)^k) := by
    intro k
    induction k with
    | zero =>
      intro u
      rw [pow_zero, mul_one, sub_self]
      exact lower_zero _
    | succ k ih =>
      intro u
      rw [show c-c*(1/2:ℝ)^(k+1) = (c-c*(1/2:ℝ)^k+c)/2 by rw [pow_succ]; ring]
      apply HasLower.half
      exact ((ih (u+1)).add (hg u)).congr (fun n => (he u n).symm)
  intro u r hr
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have hh := (ha.const_mul c).const_sub c
  rw [mul_zero, sub_zero] at hh
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hh).1 r hr).exists
  exact approximants k u r hk

theorem lower_partition {f g : ℕ → ℕ} {c d : ℝ}
    (h : HasMass (fun n => f n + g n) (c+d)) (hf : HasLower f c) (hg : HasLower g d) :
    HasMass f c := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [hf ((r+c)/2) (by linarith)] with n hn
    linarith
  · intro r hr
    filter_upwards [hg (d-(r-c)/2) (by linarith),
      (tendsto_order.mp h).2 (c+d+(r-c)/2) (by linarith)] with n hn hm
    rw [units_add] at hm
    linarith

end

end A382822.Density
