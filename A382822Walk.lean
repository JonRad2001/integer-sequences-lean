import A382822Domino
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
A short probabilistic proof for the main term of the fixed-point count.
A walk takes independent steps of length 1 and 2, equally likely. The
functional walk n f sums f(d) over walks hitting n, with their probability
weights, where d is the number of double steps. This file is elementary.
-/

namespace A382822.Density
open A382822.Domino
noncomputable section

def walk : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | 1, f => f 0 / 2
  | n+2, f => (walk (n+1) f + walk n (fun d => f (d+1))) / 2

theorem walk_add (n : ℕ) (f g : ℕ → ℝ) :
    walk n (fun d => f d + g d) = walk n f + walk n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [walk]; ring
    | n+2 =>
      simp only [walk, ih (n+1) (by omega), ih n (by omega)]
      ring

theorem walk_scale (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    walk n (fun d => a*f d) = a*walk n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [walk]; ring
    | n+2 =>
      simp only [walk, ih (n+1) (by omega), ih n (by omega)]
      ring

theorem walk_mono (n : ℕ) {f g : ℕ → ℝ} (h : ∀ d, f d ≤ g d) : walk n f ≤ walk n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    match n with
    | 0 => exact h 0
    | 1 => exact div_le_div_of_nonneg_right (h 0) (by norm_num)
    | n+2 =>
      rw [walk, walk]
      exact div_le_div_of_nonneg_right
        (add_le_add (ih (n+1) (by omega) h) (ih n (by omega) (fun d => h (d+1)))) (by norm_num)

theorem walk_error (n : ℕ) {f g e : ℕ → ℝ} (h : ∀ d, |f d - g d| ≤ e d) :
    |walk n f - walk n g| ≤ walk n e := by
  have ha := walk_mono n (f:=f) (g:=fun d => g d + e d)
    (fun d => by linarith [(abs_le.mp (h d)).2])
  have hb := walk_mono n (f:=g) (g:=fun d => f d + e d)
    (fun d => by linarith [(abs_le.mp (h d)).1])
  rw [walk_add] at ha hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Subprobability of hitting n. -/
def mass (n : ℕ) : ℝ := walk n (fun _ => 1)

theorem mass_le (n : ℕ) : mass n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact le_rfl
    | 1 => norm_num [mass, walk]
    | n+2 =>
      change (mass (n+1) + mass n)/2 ≤ 1
      linarith [ih n (by omega), ih (n+1) (by omega)]

theorem mass_eq (n : ℕ) : mass n = 2/3 + 1/3 * (-1/2:ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [mass, walk]
    | 1 => norm_num [mass, walk]
    | n+2 =>
      change (mass (n+1) + mass n)/2 = _
      rw [ih n (by omega), ih (n+1) (by omega), pow_succ, pow_succ, pow_succ]
      ring

/-- A second moment bound, uniform in the centering parameter. -/
theorem moment (n : ℕ) (t : ℝ) :
    walk n (fun d => ((n:ℝ) - 3*d + t)^2) ≤ t^2 + n := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    match n with
    | 0 => simp [walk]
    | 1 => simp only [walk, Nat.cast_zero, Nat.cast_one]; nlinarith [sq_nonneg (t-1)]
    | n+2 =>
      rw [walk]
      have h := ih (n+1) (by omega) (t+1)
      have h' := ih n (by omega) (t-1)
      have e1 : (fun d : ℕ => (((n+2:ℕ):ℝ) - 3*d + t)^2) =
          fun d : ℕ => (((n+1:ℕ):ℝ) - 3*d + (t+1))^2 := by
        funext d
        push_cast
        ring
      have e2 : (fun d : ℕ => (((n+2:ℕ):ℝ) - 3*((d+1:ℕ):ℝ) + t)^2) =
          fun d : ℕ => ((n:ℝ) - 3*d + (t-1))^2 := by
        funext d
        push_cast
        ring
      rw [e2, e1]
      push_cast at h ⊢
      linarith


def parity (d : ℕ) : ℝ := if d%2 = 0 then 1 else -1

def evenPart (d : ℕ) : ℝ := if d%2 = 0 then 1 else 0

def deviation (n : ℕ) : ℝ := walk n parity

theorem evenPart_eq (n : ℕ) : walk n evenPart = (mass n + deviation n)/2 := by
  have he : evenPart = fun d => (1/2:ℝ)*(1 + parity d) := by
    funext d
    unfold evenPart parity
    split <;> norm_num
  rw [he, walk_scale, walk_add]
  unfold mass deviation
  ring

private theorem deviation_step (n : ℕ) :
    deviation (n+2) = (deviation (n+1) - deviation n)/2 := by
  have he : (fun d => parity (d+1)) = fun d => (-1:ℝ)*parity d := by
    funext d
    unfold parity
    split_ifs <;> norm_num
    all_goals omega
  unfold deviation
  rw [walk, he, walk_scale]
  ring

theorem deviation_le (n : ℕ) : |deviation n| ≤ (9/10:ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [deviation, walk, parity]
    | 1 => norm_num [deviation, walk, parity]
    | 2 => norm_num [deviation, walk, parity]
    | n+3 =>
      have he : deviation (n+3) = (-(deviation (n+1) + deviation n))/4 := by
        rw [show n+3 = n+1+2 by omega, deviation_step, deviation_step]
        ring
      rw [he, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 4 by norm_num)]
      have hh := ih (n+1) (by omega)
      rw [pow_succ] at hh
      rw [show n+3 = n+1+1+1 by omega, pow_succ, pow_succ, pow_succ]
      linarith [ih n (by omega), abs_add_le (deviation (n+1)) (deviation n),
        pow_nonneg (show (0:ℝ) ≤ 9/10 by norm_num) n]

/-- Number of red/blue colorings of d dominoes with color difference k. -/
private def colorings : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | d+1, k => colorings d (k-1) + colorings d (k+1)

private theorem no_color (d : ℕ) (k : ℤ)
    (h : (d:ℤ)+k < 0 ∨ ((d:ℤ)+k)%2 = 1) : colorings d k = 0 := by
  induction d generalizing k with
  | zero =>
    rw [colorings, if_neg (by omega)]
  | succ d ih =>
    rw [colorings, ih (k-1) (by omega), ih (k+1) (by omega)]

private theorem color_count (d q : ℕ) (k : ℤ)
    (h : (d:ℤ)+k = 2*(q:ℤ)) : colorings d k = d.choose q := by
  induction d generalizing k q with
  | zero =>
    by_cases hq : q = 0
    · rw [hq, Nat.choose_zero_right, colorings, if_pos (by omega)]
    · rw [Nat.choose_eq_zero_of_lt (by omega), colorings, if_neg (by omega)]
  | succ d ih =>
    cases q with
    | zero =>
      rw [colorings, no_color d (k-1) (by omega), ih 0 (k+1) (by omega),
        Nat.choose_zero_right, Nat.choose_zero_right]
    | succ q =>
      rw [colorings, ih q (k-1) (by omega), ih (q+1) (k+1) (by omega),
        Nat.choose_succ_succ]

/-- The probability that d independently colored dominoes have difference k. -/
def shade (k : ℤ) (d : ℕ) : ℝ := (colorings d k : ℝ) / 2^d

theorem shade_odd (d : ℕ) (h : d%2 = 1) : shade 0 d = 0 := by
  rw [shade, no_color d 0 (by omega), Nat.cast_zero, zero_div]

def central (j : ℕ) : ℝ := (j.centralBinom : ℝ) / 4^j

theorem shade_even (j : ℕ) : shade 0 (2*j) = central j := by
  rw [shade, color_count (2*j) j 0 (by omega), central, Nat.centralBinom,
    pow_mul, show (2:ℝ)^2 = 4 by norm_num]

private theorem shade_succ (k : ℤ) :
    (fun d => shade k (d+1)) = fun d => (1/2:ℝ)*(shade (k-1) d + shade (k+1) d) := by
  funext d
  simp only [shade, colorings, Nat.cast_add, pow_succ]
  ring

theorem walk_shade (n : ℕ) (k : ℤ) : walk n (shade k) = (tiles n k : ℝ)/2^n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 => simp [walk, shade, colorings, tiles]
    | 1 => simp [walk, shade, colorings, tiles]
    | n+2 =>
      rw [walk, shade_succ, walk_scale, walk_add,
        ih (n+1) (by omega), ih n (by omega), ih n (by omega), tiles]
      push_cast
      rw [pow_succ, pow_succ, pow_succ]
      ring


/-- A deterministic estimate used in place of splitting the walk into
central and tail events. Here s = sqrt(n), and x is the Wallis-normalized
central binomial probability with d trials. -/
theorem point_bound (s d x : ℝ) (hs : 1 ≤ s) (hx : 0 < x) (hx' : x ≤ 1)
    (hu : 3*d*x^2 ≤ 1) (hl : 1 ≤ (3*d+3)*x^2) :
    s^2*s*|s*x-1| ≤ 32*(s^2+(s^2-3*d)^2) := by
  let v := |s^2-3*d|+3
  have hv : 0 ≤ v := by unfold v; positivity
  have hh : |(s*x)^2-1| ≤ x^2*v := by
    unfold v
    have hu' := mul_le_mul_of_nonneg_right (le_abs_self (s^2-3*d)) (sq_nonneg x)
    have hl' := mul_le_mul_of_nonneg_right (neg_le_abs (s^2-3*d)) (sq_nonneg x)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hb : s*|s*x-1| ≤ x*v := by
    rw [show (s*x)^2-1 = (s*x+1)*(s*x-1) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ s*x+1 by nlinarith)] at hh
    apply le_of_mul_le_mul_left _ hx
    nlinarith [abs_nonneg (s*x-1)]
  have he : s^2*x ≤ s+v := by
    have hm := mul_le_of_le_one_left hv hx'
    have hz := mul_le_mul_of_nonneg_left (le_abs_self (s*x-1)) (show 0 ≤ s by linarith)
    nlinarith
  calc
    _ = s^2*(s*|s*x-1|) := by ring
    _ ≤ s^2*(x*v) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (s^2*x)*v := by ring
    _ ≤ (s+v)*v := mul_le_mul_of_nonneg_right he hv
    _ ≤ 32*(s^2+(s^2-3*d)^2) := by
      have hv2 : v^2 ≤ 2*(s^2-3*d)^2+18 := by
        unfold v
        nlinarith [sq_nonneg (|s^2-3*d|-3), sq_abs (s^2-3*d)]
      have hs2 : 1 ≤ s^2 := by nlinarith
      nlinarith [sq_nonneg (s-v), sq_nonneg (s^2-3*d)]

theorem estimate (n : ℕ) (s a : ℝ) (hs : 1 ≤ s) (hn : s^2 = (n:ℝ))
    (wallis : ∀ j, 0 < a * central j ∧ a * central j ≤ 1 ∧
      3*(2*(j:ℝ))*(a * central j)^2 ≤ 1 ∧ 1 ≤ (3*(2*(j:ℝ))+3)*(a * central j)^2) :
    |s*a*((balanced n : ℝ)/2^n) - walk n evenPart| ≤ 64/s := by
  have h : ∀ d : ℕ, |s^2*s*(s*a*shade 0 d) - s^2*s*evenPart d| ≤
      32*(s^2*1+((n:ℝ)-3*d+0)^2) := by
    intro d
    by_cases hd : d%2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, d = 2*j := ⟨d/2, by omega⟩
      obtain ⟨hp, h1, hu, hl⟩ := wallis j
      rw [shade_even, evenPart, if_pos hd, ← mul_sub, abs_mul,
        abs_of_nonneg (show 0 ≤ s^2*s by nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) (show 0 ≤ s by linarith)]),
        mul_assoc s a, mul_one, add_zero, ← hn]
      push_cast
      exact point_bound _ _ _ hs hp h1 hu hl
    · rw [shade_odd d (by omega), evenPart, if_neg hd, mul_zero, mul_zero,
        sub_zero, abs_zero]
      positivity
  have ha := walk_error n (f:=fun d => s^2*s*(s*a*shade 0 d))
    (g:=fun d => s^2*s*evenPart d)
    (e:=fun d => 32*(s^2*1+((n:ℝ)-3*d+0)^2)) h
  rw [walk_scale, walk_scale, walk_scale, walk_scale, walk_shade, walk_add,
    walk_scale] at ha
  have ht := moment n 0
  have hm := mul_le_mul_of_nonneg_left (mass_le n) (sq_nonneg s)
  unfold mass at hm
  have hp : 0 < s := by linarith
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold balanced
  rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ s^2*s by positivity)] at ha
  nlinarith

end

end A382822.Density
