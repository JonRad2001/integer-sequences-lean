import A372983PowerClusters

/-!
A single small term after the polynomial threshold forces a backward step of six. Tracking a second
entry along the step gives a finite bound on the number of such steps.
-/

namespace A372983.Power

open A372983.General A372983.Direct
open Filter Set
open scoped Topology

variable {b : ℕ → ℕ} {C D : ℕ}

def singleTime (C Q D : ℕ) := start C D + gapTime C Q (cutoff C D)

def escapeTime (C Q D : ℕ) :=
  singleTime C Q D + 6*(C*singleTime C Q D)+1

theorem single_drop (h : Law b) (hc : Bound b C) (x : ℕ)
    (ht : singleTime C (initialCap b) D ≤ x+11) (h11 : b (x+11) ≤ D) :
    b (x+5) ≤ D ∧ b (x+6) < b x := by
  let R := cutoff C D
  have hd := (h.pos _).trans h11
  have hs : start C D ≤ x+11 := by unfold singleTime at ht;omega
  have hx : 1 ≤ x := by unfold start at hs;omega
  have hg : gapTime C (initialCap b) R ≤ x := by
    unfold R
    unfold singleTime start at ht
    omega
  have hr : D ≤ R := cutoff_ge hc.pos D
  have h9 : R ≤ b (x+9) := le_of_not_gt fun h' =>
    apart h hc (x+8) 2 R (by decide) (by omega) h'.le (h11.trans hr)
  have h10 : R ≤ b (x+10) := le_of_not_gt fun h' =>
    apart h hc (x+9) 1 R (by decide) (by omega) h'.le (h11.trans hr)
  have h5 : b (x+5) ≤ D := by
    have h8 := prior_big h hx 8 h11
    have hh := prior_high hs h8
    have hu := prior_small h hc hx 5 (by decide) h11
    have h6 := compare_small hc hx hd h8 6 (by decide) h9
    have h7 := compare_small hc hx hd h8 7 (by decide) h10
    apply le_trans _ h11
    apply stride_le h (x:=x+5) (by omega)
    change b (x+5)+b (x+6)+b (x+7) ≤ b (x+8)
    unfold cutoff at hh
    omega
  have h6 : R ≤ b (x+6) := le_of_not_gt fun h' =>
    apart h hc (x+4) 1 R (by decide) (by omega) (h5.trans hr) h'.le
  have h7 : R ≤ b (x+7) := le_of_not_gt fun h' =>
    apart h hc (x+4) 2 R (by decide) (by omega) (h5.trans hr) h'.le
  have h2 := prior_big h hx 2 h5
  have hh := prior_high hs h2
  have h3 := compare_small hc hx hd h2 3 (by decide) h6
  have h4 := compare_small hc hx hd h2 4 (by decide) h7
  refine ⟨h5,stride_reverse h hx ?_⟩
  have hD : D ≤ C*D := by simpa using Nat.mul_le_mul_right D hc.pos
  unfold cutoff at hh
  omega

theorem index_bound (h : Law b) (hc : Bound b C) (n D : ℕ) (hn : b n ≤ D) :
    n+6*b (n-5) < escapeTime C (initialCap b) D := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : singleTime C (initialCap b) D ≤ n
    · have h12 : 12 ≤ n := by unfold singleTime start at ht;omega
      let x := n-11
      have he : n=x+11 := by unfold x;omega
      rw [he] at ht hn
      obtain ⟨h5,h6⟩ := single_drop h hc x ht hn
      have hu := ih (x+5) (by omega) h5
      rw [show x+5-5=x by omega] at hu
      rw [he,show x+11-5=x+6 by omega]
      omega
    · have hu := (hc.val (n-5)).trans (Nat.mul_le_mul_left C
        (show n-5+1 ≤ singleTime C (initialCap b) D by omega))
      unfold escapeTime
      omega

theorem escapes (h : Law b) (D n : ℕ)
    (hn : escapeTime (initialBound b) (initialCap b) D ≤ n) : D < b n := by
  by_contra! h'
  have := index_bound h (bound h) n D h'
  omega

theorem goes_to_infinity (h : Law b) : Tendsto b atTop atTop := by
  rw [tendsto_atTop]
  intro D
  exact eventually_atTop.2 ⟨_,fun n hn => (escapes h D n hn).le⟩

theorem sublinear (h : Law b) : Tendsto (ratio b) atTop (𝓝 0) := by
  let C := initialBound b
  have hc : Bound b C := bound h
  have hh : Tendsto (fun n => (C:ℝ)/(b (n-3):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(C:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp ((goes_to_infinity h).comp (tendsto_sub_atTop_nat 3)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) hh
    (Eventually.of_forall fun n => by unfold ratio; positivity) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hp := h.pos (n-3)
  have he : b (n-3)*b n ≤ C*(n-3) := by
    have := hc.prod (n-3) 0 (by omega) (by decide)
    rwa [Nat.add_zero,show n-3+3=n by omega] at this
  have hu := he.trans (Nat.mul_le_mul_left C (Nat.sub_le n 3))
  change (b n:ℝ)/n ≤ (C:ℝ)/(b (n-3):ℝ)
  rw [div_le_div_iff₀ (by exact_mod_cast (show 0<n by omega) : (0:ℝ) < n)
    (by exact_mod_cast hp : (0:ℝ) < b (n-3)),mul_comm (b n:ℝ)]
  exact_mod_cast hu

/-- Setting the unused term f(0) to zero makes the threshold depend on
the actual three initial terms, the first computed term and D only. -/
def normalized (f : ℕ → ℕ) (n : ℕ) := if n=0 then 0 else f n

def threshold (f : ℕ → ℕ) (D : ℕ) :=
  escapeTime (initialBound (plusOne (normalized f))) (initialCap (plusOne (normalized f))) D

theorem effective_bound (f : ℕ → ℕ)
    (hr : ∀ n : ℕ, 4 ≤ n →
      f n = (f (n-1)+f (n-2)+n)/(f (n-3)+1))
    (D n : ℕ) (ht : threshold f D ≤ n) : D ≤ f n := by
  have hr' : A372983.Family.Rec (normalized f) := by
    intro i hi
    simp only [normalized,if_neg (show i ≠ 0 by omega),if_neg (show i-1 ≠ 0 by omega),
      if_neg (show i-2 ≠ 0 by omega),if_neg (show i-3 ≠ 0 by omega)]
    exact hr i hi
  have he := escapes (law_of_rec hr') D n ht
  have hn : n ≠ 0 := by unfold threshold escapeTime at ht; omega
  simp only [plusOne,normalized,if_neg hn] at he
  omega

theorem arbitrary_starts (f : ℕ → ℕ)
    (hr : ∀ n : ℕ, 4 ≤ n →
      f n = (f (n-1)+f (n-2)+n)/(f (n-3)+1)) :
    Tendsto (fun n => (f n:ℝ)/n) atTop (𝓝 0) ∧ Tendsto f atTop atTop := by
  have h := law_of_rec (f:=f) hr
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x:=(0:ℝ))) (sublinear h) (fun n => by positivity) (fun n => ?_)
    change (f n:ℝ)/(n:ℝ) ≤ (plusOne f n:ℝ)/(n:ℝ)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ (f n))) (by positivity)
  · rw [tendsto_atTop]
    intro D
    exact eventually_atTop.2 ⟨threshold f D,effective_bound f hr D⟩




end A372983.Power
