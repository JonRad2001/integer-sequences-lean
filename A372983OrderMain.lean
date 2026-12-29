import A372983OrderSpread
import A372983OrderRecord

/-!
Square-root order for every choice of nonnegative natural starting values.
No asymptotic assumption about the discontinuous rounding errors is made.
-/

namespace A372983.Order

open A372983.General A372983.Direct A372983.Power Filter

variable {b : ℕ → ℕ} {K : ℕ}

/-- The auxiliary parameter is deliberately symbolic. The numbers in this
explicit bound are not intended for numerical evaluation. -/
theorem square_lower (h : Law b) (hk : 16 ≤ K) (N : ℕ) :
    N ≤ quadratic (initialBound b) (required K)
      (escapeTime (initialBound b) (initialCap b) 1) * (b N)^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_contra! hfail
    obtain ⟨H,r,hH⟩ := make_record h (bound h) rfl ih hfail (power_lower h N)
    exact r.give_fine.impossible hk le_rfl hH

theorem square_bounds (h : Law b) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, 4 ≤ n → n ≤ B*(b n)^2 ∧ (b n)^2 ≤ B*n := by
  have general : ∀ K : ℕ, 16 ≤ K →
      ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, 4 ≤ n → n ≤ B*(b n)^2 ∧ (b n)^2 ≤ B*n := by
    intro k hk
    let C := initialBound b
    let R := quadratic C (required k) (escapeTime C (initialCap b) 1)
    have hl (n : ℕ) : n ≤ R*(b n)^2 := square_lower h hk n
    refine ⟨R+R*C^2+1,by omega,?_⟩
    intro n hn
    refine ⟨(hl n).trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
    let t := n-3
    have hu : b n*b t ≤ C*t := by
      have := (bound h).prod t 0 (by unfold t;omega) (by decide)
      rwa [Nat.add_zero,show t+3=n by unfold t;omega,Nat.mul_comm (b t)] at this
    have hp := h.pos t
    refine Nat.le_of_mul_le_mul_right
      (show (b n)^2*(b t)^2 ≤ (R+R*C^2+1)*n*(b t)^2 from ?_) (by positivity)
    calc
      _ = (b n*b t)^2 := (mul_pow _ _ _).symm
      _ ≤ (C*t)^2 := Nat.pow_le_pow_left hu _
      _ = C^2*t*t := by ring
      _ ≤ C^2*t*(R*(b t)^2) := Nat.mul_le_mul_left _ (hl t)
      _ = R*C^2*t*(b t)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by omega) (by unfold t;omega))
  exact general 16 le_rfl

theorem square_integer (f : ℕ → ℕ)
    (hr : ∀ n : ℕ, 4 ≤ n →
      f n = (f (n-1)+f (n-2)+n)/(f (n-3)+1)) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, B < n → n ≤ B*(f n)^2 ∧ (f n)^2 ≤ B*n := by
  obtain ⟨A,hA,h⟩ := square_bounds (law_of_rec (f:=f) hr)
  refine ⟨4*A,by omega,fun n hn => ?_⟩
  obtain ⟨hl,hu⟩ := h n (by omega)
  unfold plusOne at hl hu
  have hp : 1 ≤ f n := by
    by_contra! h'
    rw [show f n=0 by omega] at hl
    simp at hl
    omega
  constructor
  · have hh := Nat.mul_le_mul_left A (Nat.pow_le_pow_left
      (show f n+1 ≤ 2*f n by omega) 2)
    exact hl.trans (hh.trans_eq (by ring))
  · exact (Nat.pow_le_pow_left (Nat.le_succ (f n)) 2).trans
      (hu.trans (Nat.mul_le_mul_right _ (by omega)))

/-- Every solution of the original recurrence, with completely arbitrary
natural starting values, has order square root of the index. -/
theorem arbitrary_starts (f : ℕ → ℕ)
    (hr : ∀ n : ℕ, 4 ≤ n →
      f n = (f (n-1)+f (n-2)+n)/(f (n-3)+1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      Real.sqrt n / C ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ C*Real.sqrt n := by
  obtain ⟨B,hB,h⟩ := square_integer f hr
  have hp : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hs : (1:ℝ) ≤ Real.sqrt B := by simpa using Real.sqrt_le_sqrt hp
  refine ⟨Real.sqrt B,hs,?_⟩
  filter_upwards [eventually_gt_atTop B] with n hn
  obtain ⟨hl,hu⟩ := h n hn
  constructor
  · rw [div_le_iff₀ (by linarith : 0 < Real.sqrt B),mul_comm]
    have he := Real.sqrt_le_sqrt
      (show (n:ℝ) ≤ (B:ℝ)*(f n:ℝ)^2 by exact_mod_cast hl)
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at he
    exact he
  · have he := Real.sqrt_le_sqrt
      (show (f n:ℝ)^2 ≤ (B:ℝ)*(n:ℝ) by exact_mod_cast hu)
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at he
    exact he




end A372983.Order
