import A372983Rows
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
OEIS A372983, both questions by Charles R. Greathouse IV, 16 July 2024.

With the original initialization and recurrence, a(n) is between
floor(sqrt(n))-2 and floor(sqrt(n))+4 for all n >= 1. Both endpoints
occur infinitely often. In particular a(n)/sqrt(n) tends to one.
No record from the fourth term on exceeds the previous record by more
than one. The jump of size two at the third term is deliberately excluded.
-/

namespace A372983
open Filter Real
open scoped Real Topology

theorem good_from_four {n : ℕ} (h : 4 ≤ n) : Good n.sqrt n :=
  row_good n.sqrt n (Nat.le_sqrt'.mpr h) (Nat.sqrt_le' n) (Nat.lt_succ_sqrt' n)

theorem integer_bounds (n : ℕ) (h : 1 ≤ n) :
    n.sqrt ≤ a n+2 ∧ a n ≤ n.sqrt+4 := by
  by_cases hn : 4 ≤ n
  · have hh := good_from_four hn
    exact ⟨hh.1, hh.2.1⟩
  have hroot : 1 = n.sqrt := Nat.eq_sqrt'.mpr ⟨h,lt_of_not_ge hn⟩
  rw [← hroot]
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl <;> decide

/-- The upper bound is attained at the end of one row in every 24. -/
theorem sharp_upper (k : ℕ) :
    let n := (29+24*k)^2-1
    a n = n.sqrt+4 := by
  let m := 28+24*k
  have he : (29+24*k)^2-1 = m^2+2*m := by
    have hh : (29+24*k)^2 = m^2+2*m+1 := by unfold m; ring
    omega
  have hs : ((29+24*k)^2-1).sqrt = m := by
    rw [he, Nat.sqrt_add_eq' _ (by omega)]
  have hw := window ((29+24*k)^2) (by nlinarith [Nat.zero_le k, Nat.zero_le (k^2)])
  have hz := hw.2.2
  rw [boundary_extend _ _ (by decide), state29] at hz
  change 32+24*k = a ((29+24*k)^2-1) at hz
  dsimp only
  rw [← hz, hs]
  unfold m
  omega

/-- The lower bound is attained at the beginning of one row in every 24. -/
theorem sharp_lower (k : ℕ) :
    let n := (43+24*k)^2
    a n + 2 = n.sqrt := by
  dsimp only
  rw [Nat.sqrt_eq', eval (by nlinarith [Nat.zero_le k, Nat.zero_le (k^2)]), boundary_extend _ _ (by decide), state43]
  have hw : value ((43+24*k)^2) ((⟨46,44,44,46⟩ : State).shift (24*k)) = 41+24*k := by
    unfold value
    simp only [State.shift]
    apply Nat.div_eq_of_lt_le <;> nlinarith
  rw [hw]
  omega

theorem real_bounds (n : ℕ) (h : 1 ≤ n) :
    -3 < (a n : ℝ) - √(n:ℝ) ∧ (a n : ℝ) - √(n:ℝ) ≤ 4 := by
  obtain ⟨hl,hu⟩ := integer_bounds n h
  have hl' : (n.sqrt:ℝ) ≤ (a n:ℝ)+2 := by exact_mod_cast hl
  have hu' : (a n:ℝ) ≤ (n.sqrt:ℝ)+4 := by exact_mod_cast hu
  constructor
  · linarith [Real.real_sqrt_lt_nat_sqrt_succ (a:=n)]
  · linarith [Real.nat_sqrt_le_real_sqrt (a:=n)]

/-- A precise answer to the first question. -/
theorem asymptotic :
    Tendsto (fun n : ℕ => (a n:ℝ) / √(n:ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds.div_atTop h (a:=(3:ℝ))).const_sub 1
  have hu := (tendsto_const_nhds.div_atTop h (a:=(4:ℝ))).const_add 1
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < √(n:ℝ) := by positivity
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [(real_bounds n hn).1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < √(n:ℝ) := by positivity
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith [(real_bounds n hn).2]

/-- The existential record jump in the second question never occurs. -/
theorem no_record_skip :
    ¬∃ n : ℕ, 3 < n ∧ ∀ k : ℕ, 1 ≤ k → k < n → a n > a k + 1 := by
  rintro ⟨n,hn,h⟩
  obtain ⟨i,hi,hu,he⟩ := (peak_exact n hn).1
  have hh := h i hi hu
  have hr := (good_from_four hn).2.2
  omega

/-- Every new record from the fourth term onward exceeds the previous
maximum by exactly one. -/
theorem record_step (n : ℕ) (hn : 3 < n)
    (h : ∀ k : ℕ, 1 ≤ k → k < n → a k < a n) :
    ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ a n = a i+1 ∧
      ∀ k : ℕ, 1 ≤ k → k < n → a k ≤ a i := by
  obtain ⟨⟨i,hi,hu,he⟩,hm⟩ := peak_exact n hn
  have hh := h i hi hu
  have hr := (good_from_four hn).2.2
  exact ⟨i,hi,hu,by omega,by rw [he]; exact hm⟩

#print axioms integer_bounds
#print axioms sharp_upper
#print axioms sharp_lower
#print axioms real_bounds
#print axioms asymptotic
#print axioms no_record_skip
#print axioms record_step

end A372983
