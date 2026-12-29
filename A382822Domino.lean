import A382822Blocks
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
OEIS A382822 and the balanced domino tilings of A098482.

For each N >= 3, twice the number of fixed points below 2^N equals
5 + B(N-1) + 2 B(N-2). Here B(n) counts tilings of a strip of length
n by unit squares, red dominoes and blue dominoes, with an equal
number of both colors. We use the elementary last-tile recurrence.

This proof uses only integer arithmetic and the fixed point theorems
from A382822Blocks. It needs no asymptotic or analytic assumptions.
-/

namespace A382822.Domino

open A382822.Blocks

/-- Count by summing a function over the half-open interval [0,n). -/
def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

/-- The extra guard removes the auxiliary value oeis 0. -/
noncomputable def fixed (x : ℕ) : ℕ := if 0 < x ∧ oeis x = x then 1 else 0

/-- The number of positive fixed points strictly less than 2^N. -/
noncomputable def fixedBelow (N : ℕ) : ℕ := tally fixed (2^N)

/-- Number of colored strip tilings of length n with red count minus
blue count equal to k. The last tile is a square, red, or blue. -/
def tiles : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | n+2, k => tiles (n+1) k + tiles n (k-1) + tiles n (k+1)

/-- The balanced tiling interpretation of A098482. -/
def balanced (n : ℕ) : ℕ := tiles n 0

private theorem bisect {f g h : ℕ → ℕ} (n : ℕ)
    (e : ∀ p, f (2*p) + f (2*p+1) = g p + h p) :
    tally f (2*n) = tally g n + tally h n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, tally, tally, ih, tally, tally]
    have := e n
    omega

/-- Digit-sum discrepancy under division by three. -/
def diff (p : ℕ) : ℤ := (wt p : ℤ) - (wt (p/3) : ℤ)

private theorem w_even (p : ℕ) : wt (2*p) = wt p := by
  by_cases hp : p = 0
  · rw [hp, Nat.mul_zero]
  · rw [wt, if_neg (by omega), show 2*p/2 = p by omega, show 2*p%2 = 0 by omega, Nat.add_zero]

private theorem w_odd (p : ℕ) : wt (2*p+1) = wt p + 1 := by
  rw [wt, if_neg (by omega), show (2*p+1)/2 = p by omega, show (2*p+1)%2 = 1 by omega]

private theorem d_even (p : ℕ) :
    diff (2*p) = diff p - if p%3 = 2 then 1 else 0 := by
  unfold diff
  rw [w_even]
  split
  · rw [show 2*p/3 = 2*(p/3)+1 by omega, w_odd]
    omega
  · rw [show 2*p/3 = 2*(p/3) by omega, w_even]
    omega

private theorem d_odd (p : ℕ) :
    diff (2*p+1) = diff p + if p%3 = 0 then 1 else 0 := by
  unfold diff
  rw [w_odd]
  split
  · rw [show (2*p+1)/3 = 2*(p/3) by omega, w_even]
    omega
  · rw [show (2*p+1)/3 = 2*(p/3)+1 by omega, w_odd]
    omega

/-- Joint distribution of the remainder and digit discrepancy. -/
private def hit (j : ℕ) (r : ℤ) (p : ℕ) : ℕ :=
  if p%3 = j ∧ diff p = r then 1 else 0

private def U (n j : ℕ) (r : ℤ) : ℕ := tally (hit j r) (2^n)

private theorem u0 (n : ℕ) (r : ℤ) :
    U (n+1) 0 r = U n 0 r + U n 1 r := by
  unfold U
  rw [Nat.pow_succ']
  apply bisect
  intro p
  unfold hit
  rw [d_even, d_odd]
  split_ifs <;> omega

private theorem u2 (n : ℕ) (r : ℤ) :
    U (n+1) 2 r = U n 2 r + U n 1 r := by
  unfold U
  rw [Nat.pow_succ']
  apply bisect
  intro p
  unfold hit
  rw [d_even, d_odd]
  split_ifs <;> omega

private theorem u1 (n : ℕ) (r : ℤ) :
    U (n+1) 1 r = U n 0 (r-1) + U n 2 (r+1) := by
  unfold U
  rw [Nat.pow_succ']
  apply bisect
  intro p
  unfold hit
  rw [d_even, d_odd]
  split_ifs <;> omega

private theorem initial (j : ℕ) (r : ℤ) :
    U 0 j r = if 0 = j ∧ 0 = r then 1 else 0 := by
  simp [U, tally, hit, diff]

private theorem difference (n : ℕ) (r : ℤ) :
    U n 0 r = U n 2 r + if r = 0 then 1 else 0 := by
  induction n with
  | zero =>
    simp [initial, eq_comm]
  | succ n ih =>
    rw [u0, u2, ih]
    omega

/-- Center the last row at r = 1. -/
private def Y (n : ℕ) (k : ℤ) := U n 2 (1+k)

private theorem y0 (k : ℤ) : Y 0 k = 0 := by simp [Y, initial]
private theorem y1 (k : ℤ) : Y 1 k = 0 := by
  unfold Y
  rw [u2]
  simp [initial]

private theorem u1y (n : ℕ) (k : ℤ) :
    U (n+1) 1 (1+k) =
      Y n (k-1) + Y n (k+1) + if k = 0 then 1 else 0 := by
  unfold Y
  rw [u1, difference, show 1+k-1 = 1+(k-1) by omega, show 1+k+1 = 1+(k+1) by omega]
  split_ifs <;> omega

private theorem yrec (n : ℕ) (k : ℤ) :
    Y (n+2) k = Y (n+1) k + Y n (k-1) + Y n (k+1) +
      if k = 0 then 1 else 0 := by
  change U (n+1+1) 2 (1+k) = _
  rw [u2, u1y]
  change Y (n+1) k + _ = _
  omega

private theorem ysym (n : ℕ) (k : ℤ) : Y n (-k) = Y n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 => rw [y0, y0]
    | 1 => rw [y1, y1]
    | n+2 =>
      rw [yrec, yrec, ih (n+1) (by omega), show -k-1 = -(k+1) by omega,
        show -k+1 = -(k-1) by omega, ih n (by omega), ih n (by omega)]
      split_ifs <;> omega

private theorem tiling_identity (n : ℕ) (k : ℤ) :
    U (n+1) 1 (1+k) = tiles n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 => rw [u1y, y0, y0, tiles, Nat.zero_add]
    | 1 => rw [u1y, y1, y1, tiles, Nat.zero_add]
    | n+2 =>
      have h := ih (n+1) (by omega) k
      rw [u1y] at h
      rw [tiles, ← ih n (by omega) (k-1), ← ih n (by omega) (k+1), u1y (n+2)]
      unfold Y at h ⊢
      rw [u2 (n+1), u2 (n+1)]
      omega

private theorem balanced_eq (n : ℕ) : balanced n = 2*Y n 1 + 1 := by
  rw [balanced, ← tiling_identity, u1y,
    show (0:ℤ)-1 = -1 by decide, show (0:ℤ)+1 = 1 by decide, ysym, if_pos rfl]
  omega

private theorem pair (p k : ℕ) :
    (2^(2*k)*p)%3 = p%3 ∧
    diff (2^(2*k)*p) = diff p - if p%3 = 0 then 0 else (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 2^(2*(k+1))*p = 2*(2*(2^(2*k)*p)) := by
      rw [show 2*(k+1) = 2*k+1+1 by omega, Nat.pow_succ', Nat.pow_succ',
        Nat.mul_assoc, Nat.mul_assoc]
    rw [he, d_even, d_even, ih.2]
    split_ifs <;> omega

private theorem trailing (x u : ℕ) : ord (2^u*(2*x+1)) = u := by
  induction u with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, ord, if_pos (by omega)]
  | succ u ih =>
    have hp : 0 < 2^u*(2*x+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [Nat.pow_succ', Nat.mul_assoc, ord, if_neg (by omega),
      show 2*(2^u*(2*x+1))/2 = 2^u*(2*x+1) by omega, ih]

private theorem criterion (x : ℕ) {u : ℕ} (hu : 0 < u) :
    fixed (2^u*(2*x+1)) =
      if (2^u*(2*x+1))%3 ≠ 0 ∧ diff (2^u*(2*x+1)) + u = 2 then 1 else 0 := by
  have hp : 0 < 2^u*(2*x+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have he : (2^u*(2*x+1))%2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, u = k+1 := ⟨u-1, by omega⟩
    rw [Nat.pow_succ', Nat.mul_assoc]
    omega
  simp only [fixed, even_fixed hp he, trailing]
  unfold diff
  split_ifs <;> omega

private theorem odd_ones (k x : ℕ) :
    fixed (2^(2*k+1)*(2*x+1)) = hit 0 (-(k:ℤ)) x + hit 2 (2-(k:ℤ)) x := by
  rw [criterion x (by omega)]
  have he : 2^(2*k+1)*(2*x+1) = 2*(2^(2*k)*(2*x+1)) := by
    rw [Nat.pow_succ', Nat.mul_assoc]
  have hh := pair (2*x+1) k
  rw [he, d_even, hh.2, d_odd]
  unfold hit
  split_ifs <;> omega

private theorem even_ones (k x : ℕ) :
    fixed (2^(2*k+2)*(2*x+1)) = hit 0 (-(k:ℤ)) x + hit 2 (1-(k:ℤ)) x := by
  rw [criterion x (by omega)]
  have hh := pair (2*x+1) (k+1)
  rw [show 2*(k+1) = 2*k+2 by omega] at hh
  rw [hh.2, d_odd]
  unfold hit
  split_ifs <;> omega

/-- Fixed points evaluated on 2^u times a prefix of n bits. -/
private noncomputable def H (n u : ℕ) := tally (fun x => fixed (2^u*x)) (2^n)

private theorem h0 (u : ℕ) : H 0 u = 0 := by simp [H, tally, fixed]

private theorem tally_add (f g : ℕ → ℕ) (n : ℕ) :
    tally (fun x => f x + g x) n = tally f n + tally g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, ih, tally, tally]
    omega

private theorem next_H (n u : ℕ) (r s : ℤ)
    (h : ∀ x, fixed (2^u*(2*x+1)) = hit 0 r x + hit 2 s x) :
    H (n+1) u = H n (u+1) + (U n 0 r + U n 2 s) := by
  unfold H U
  rw [Nat.pow_succ', ← tally_add]
  apply bisect
  intro p
  rw [h, show 2^u*(2*p) = 2^(u+1)*p by rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm]]

private theorem shift0 (n k : ℕ) :
    U n 0 (-(k:ℤ)) = Y n (k+1) + if k = 0 then 1 else 0 := by
  rw [difference, ← ysym]
  unfold Y
  rw [show 1 + -((k:ℤ)+1) = -(k:ℤ) by omega]
  split_ifs <;> omega

private theorem hodd (n k : ℕ) :
    H (n+1) (2*k+1) =
    H n (2*k+2) + Y n (k+1) + Y n ((k:ℤ)-1) + if k = 0 then 1 else 0 := by
  have he : U n 2 (2-(k:ℤ)) = Y n ((k:ℤ)-1) := by
    rw [← ysym]
    unfold Y
    rw [show 1 + -((k:ℤ)-1) = 2-(k:ℤ) by omega]
  rw [next_H _ _ _ _ (odd_ones k), shift0, he, show 2*k+1+1 = 2*k+2 by omega]
  omega

private theorem heven (n k : ℕ) :
    H (n+1) (2*k+2) =
    H n (2*(k+1)+1) + Y n (k+1) + Y n k + if k = 0 then 1 else 0 := by
  have he : U n 2 (1-(k:ℤ)) = Y n k := by
    rw [← ysym]
    unfold Y
    rw [show 1 + -(k:ℤ) = 1-(k:ℤ) by omega]
  rw [next_H _ _ _ _ (even_ones k), shift0, he, show 2*k+2+1 = 2*(k+1)+1 by omega]
  omega

private theorem ypos (n k : ℕ) :
    Y (n+2) ((k:ℤ)+1) =
    Y (n+1) ((k:ℤ)+1) + Y n k + Y n ((k:ℤ)+2) := by
  rw [yrec, show (k:ℤ)+1-1 = k by omega, show (k:ℤ)+1+1 = (k:ℤ)+2 by omega,
    if_neg (by omega), Nat.add_zero]

private theorem delta (n k : ℕ) :
    (if k = 0 then (if n+1 = 0 then 1 else 2) else 0) =
    (if k = 0 then 1 else 0) + (if k = 0 then 1 else 0) := by
  by_cases h : k = 0 <;> simp [h]

/-- Passing two more trailing zeros increases k by one. The two
contributions for the discarded odd parts telescope by the Y recurrence. -/
private theorem collapse (n k : ℕ) :
    H (n+1) (2*k+1) =
    Y (n+1) ((k:ℤ)+1) + Y n ((k:ℤ)+1) + Y n ((k:ℤ)-1) +
      if k = 0 then (if n = 0 then 1 else 2) else 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 =>
      rw [hodd, h0, y0, y0, y1]
      split_ifs <;> omega
    | 1 =>
      rw [hodd, heven, h0, ypos, y1, y1, y0, y0, y0, delta 0 k]
      omega
    | n+2 =>
      have hh := ih n (by omega) (k+1)
      rw [if_neg (show k+1 ≠ 0 by omega),
        show ((k+1:ℕ):ℤ)+1 = (k:ℤ)+2 by omega,
        show ((k+1:ℕ):ℤ)-1 = (k:ℤ) by omega] at hh
      rw [hodd, heven, hh]
      have h := ypos n k
      have h' := ypos (n+1) k
      rw [show n+1+2 = n+2+1 by omega, show n+1+1 = n+2 by omega] at h'
      rw [delta (n+1) k]
      omega

private theorem fixed_odd (p : ℕ) :
    fixed (2*p+1) = if p < 2 then 1 else 0 := by
  simp only [fixed, odd_fixed (show (2*p+1)%2 = 1 by omega)]
  split_ifs <;> omega

private theorem odd_total (n : ℕ) (hn : 2 ≤ n) :
    tally (fun x => fixed (2*x+1)) n = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  clear hn
  induction k with
  | zero =>
    have h1 : fixed 1 = 1 := fixed_odd 0
    have h3 : fixed 3 = 1 := fixed_odd 1
    simp [tally, h1, h3]
  | succ k ih =>
    rw [show k.succ+2 = k+2+1 by omega, tally, ih, fixed_odd, if_neg (by omega)]

private theorem separate (m : ℕ) (hm : 1 ≤ m) : fixedBelow (m+1) = H m 1 + 2 := by
  have hp : 2 ≤ 2^m := by
    have := Nat.lt_two_pow_self (n := m)
    omega
  rw [← odd_total (2^m) hp]
  unfold fixedBelow H
  rw [Nat.pow_succ']
  apply bisect
  intro p
  rfl

/-- An exact count of the fixed points of A382822 in terms of balanced
domino tilings. The proof includes all N from 3 onward. -/
theorem fixed_point_count (N : ℕ) (hN : 3 ≤ N) :
    2 * fixedBelow N = balanced (N-1) + 2 * balanced (N-2) + 5 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n+3 := ⟨N-3, by omega⟩
  have hh := collapse (n+1) 0
  rw [if_pos rfl, if_neg (by omega), show ((0:ℕ):ℤ) + 1 = 1 by decide,
    show ((0:ℕ):ℤ) - 1 = -1 by decide, ysym,
    show n+1+1 = n+2 by omega, show 2*0+1 = 1 by decide] at hh
  rw [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega,
      show n+3 = n+2+1 by omega, separate _ (by omega), balanced_eq, balanced_eq]
  omega

#print axioms fixed_point_count

/-!
The exact two binomial expressions from https://oeis.org/A098482
(revision 53, 27 July 2026), including the cutoff at floor(n/4).
-/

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

/-- Exactly d dominoes occupy d of n-d tile positions. -/
private def term (n : ℕ) (k : ℤ) (d : ℕ) : ℕ :=
  (n-d).choose d * colorings d k

private theorem next_term (n d : ℕ) (k : ℤ) :
    term (n+2) k (d+1) =
    term (n+1) k (d+1) + term n (k-1) d + term n (k+1) d := by
  unfold term
  by_cases hd : d ≤ n
  · rw [show n+2-(d+1) = (n-d)+1 by omega, show n+1-(d+1) = n-d by omega,
      Nat.choose_succ_succ, Nat.add_mul, colorings, Nat.mul_add, Nat.mul_add]
    omega
  · rw [Nat.choose_eq_zero_of_lt (show n+2-(d+1) < d+1 by omega),
      Nat.choose_eq_zero_of_lt (show n+1-(d+1) < d+1 by omega),
      Nat.choose_eq_zero_of_lt (show n-d < d by omega)]
    simp

private theorem small_sum (n m : ℕ) (k : ℤ) (hn : n ≤ 1) (hm : 0 < m) :
    (∑ d ∈ Finset.range m, term n k d) = (if k = 0 then 1 else 0) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r+1 := ⟨m-1, by omega⟩
  have vanish (d : ℕ) : term n k (d+1) = 0 := by
    unfold term
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul]
  rw [Finset.sum_range_succ']
  simp only [vanish]
  simp [term, colorings]

private theorem expansion (n m : ℕ) (k : ℤ) (hm : n/2 < m) :
    (∑ d ∈ Finset.range m, term n k d) = tiles n k := by
  induction n using Nat.strong_induction_on generalizing m k with
  | h n ih =>
    match n with
    | 0 => rw [tiles]; exact small_sum _ _ _ (by decide) (by omega)
    | 1 => rw [tiles]; exact small_sum _ _ _ (by decide) (by omega)
    | n+2 =>
      obtain ⟨r, rfl⟩ : ∃ r, m = r+1 := ⟨m-1, by omega⟩
      have hh := ih (n+1) (by omega) (r+1) k (by omega)
      rw [Finset.sum_range_succ'] at hh
      have ht : term (n+2) k 0 = term (n+1) k 0 := by simp [term]
      rw [Finset.sum_range_succ', tiles, ht]
      simp only [next_term, Finset.sum_add_distrib]
      rw [ih n (by omega) r (k-1) (by omega), ih n (by omega) r (k+1) (by omega)]
      omega

private theorem pair_sum (n m : ℕ) :
    (∑ d ∈ Finset.range (2*m), term n 0 d) =
      ∑ j ∈ Finset.range m, (n-2*j).choose (2*j) * (2*j).choose j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : term n 0 (2*m+1) = 0 := by
      unfold term
      rw [no_color (2*m+1) 0 (by omega), Nat.mul_zero]
    have he : term n 0 (2*m) = (n-2*m).choose (2*m) * (2*m).choose m := by
      unfold term
      rw [color_count (2*m) m 0 (by omega)]
    rw [show 2*(m+1) = 2*m+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, hv, he, Nat.add_zero, Finset.sum_range_succ]

/-- Formula of Greg Dresden and Leo Zhang, 8 July 2025, A098482. -/
def a098482 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n/4+1), (n-2*j).choose (2*j) * (2*j).choose j

/-- Rigorous equivalence of the tiling recurrence and the OEIS formula. -/
theorem balanced_binomial (n : ℕ) : balanced n = a098482 n := by
  unfold balanced a098482
  rw [← pair_sum, expansion _ _ _ (by omega)]

/-- The other formula listed in the same OEIS entry. -/
theorem a098482_alt (n : ℕ) :
    a098482 n = ∑ j ∈ Finset.range (n/4+1), (n-2*j).choose j * (n-3*j).choose j := by
  unfold a098482
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.choose_mul (show j ≤ 2*j by omega), show 2*j-j = j by omega,
    show n-2*j-j = n-3*j by omega]

/-- Exact count of fixed points using the OEIS binomial formula itself. -/
theorem fixed_point_count_binomial (N : ℕ) (hN : 3 ≤ N) :
    2 * fixedBelow N = a098482 (N-1) + 2 * a098482 (N-2) + 5 := by
  rw [fixed_point_count N hN, balanced_binomial, balanced_binomial]

#print axioms balanced_binomial
#print axioms a098482_alt
#print axioms fixed_point_count_binomial

end A382822.Domino
