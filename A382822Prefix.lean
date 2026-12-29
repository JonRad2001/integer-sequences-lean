import A382822Domino

/-!
Arbitrary binary prefixes for the fixed points of A382822. This module
contains only exact identities on natural numbers. The prefix may be
zero, and hence the formulas also cover the first dyadic interval.
-/

namespace A382822.Density
open A382822.Domino A382822.Blocks

/-- Sum over [v * 2^n, (v+1) * 2^n). -/
def box (v n : ℕ) (f : ℕ → ℕ) := tally (fun j => f (v*2^n+j)) (2^n)

private theorem bisect {f g h : ℕ → ℕ} (n : ℕ)
    (e : ∀ p, f (2*p) + f (2*p+1) = g p + h p) :
    tally f (2*n) = tally g n + tally h n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, tally, tally, ih, tally, tally]
    have := e n
    omega

private theorem tally_add (f g : ℕ → ℕ) (n : ℕ) :
    tally (fun x => f x + g x) n = tally f n + tally g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, ih, tally, tally]
    omega

private theorem box_bisect {f g h : ℕ → ℕ} (v n : ℕ)
    (e : ∀ p, f (2*p) + f (2*p+1) = g p + h p) :
    box v (n+1) f = box v n g + box v n h := by
  unfold box
  rw [Nat.pow_succ', ← Nat.mul_assoc v 2, Nat.mul_comm v 2, Nat.mul_assoc 2 v]
  apply bisect
  intro p
  rw [show 2*(v*2^n)+2*p = 2*(v*2^n+p) by omega,
    show 2*(v*2^n)+(2*p+1) = 2*(v*2^n+p)+1 by omega]
  exact e _

private theorem box_add (v n : ℕ) (f g : ℕ → ℕ) :
    box v n (fun p => f p + g p) = box v n f + box v n g :=
  tally_add _ _ _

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

def U (v n j : ℕ) (r : ℤ) : ℕ := box v n (hit j r)

theorem u0 (v n : ℕ) (r : ℤ) :
    U v (n+1) 0 r = U v n 0 r + U v n 1 r := by
  unfold U
  apply box_bisect
  intro p
  unfold hit
  rw [d_even, d_odd]
  split_ifs <;> omega

theorem u2 (v n : ℕ) (r : ℤ) :
    U v (n+1) 2 r = U v n 2 r + U v n 1 r := by
  unfold U
  apply box_bisect
  intro p
  unfold hit
  rw [d_even, d_odd]
  split_ifs <;> omega

theorem u1 (v n : ℕ) (r : ℤ) :
    U v (n+1) 1 r = U v n 0 (r-1) + U v n 2 (r+1) := by
  unfold U
  apply box_bisect
  intro p
  unfold hit
  rw [d_even, d_odd]
  split_ifs <;> omega

private theorem initial (v j : ℕ) (r : ℤ) :
    U v 0 j r = if v%3 = j ∧ diff v = r then 1 else 0 := by
  simp [U, box, tally, hit]

private theorem urec (v n : ℕ) (r : ℤ) :
    U v (n+2+1) 1 r = U v (n+1+1) 1 r + U v (n+1) 1 (r-1) + U v (n+1) 1 (r+1) := by
  rw [u1, u0, u2, u1 v (n+1)]
  omega

/-- The state v mod 3 = 1 gives a difference of two tiling counts. -/
def extra (v : ℕ) : ℕ := if v%3 = 1 then 1 else 0

def bias (v : ℕ) : ℤ := if v%3 = 0 then 1 else if v%3 = 2 then -1 else 0

def center (v : ℕ) (r : ℤ) : ℤ := r - diff v - bias v

theorem middle (v n : ℕ) (r : ℤ) :
    U v (n+1) 1 r + extra v * tiles n (center v r) =
    tiles (n+extra v) (center v r) := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    match n with
    | 0 =>
      rw [u1, initial, initial]
      unfold center bias extra
      rcases (show v%3 = 0 ∨ v%3 = 1 ∨ v%3 = 2 by omega) with hv | hv | hv <;>
        simp [hv, tiles] <;> split_ifs <;> omega
    | 1 =>
      rw [u1, u0, u2, initial, initial, initial, initial]
      unfold center bias extra
      rcases (show v%3 = 0 ∨ v%3 = 1 ∨ v%3 = 2 by omega) with hv | hv | hv <;>
        simp [hv, tiles] <;> split_ifs <;> omega
    | n+2 =>
      have h := ih (n+1) (by omega) r
      have ha := ih n (by omega) (r-1)
      have hb := ih n (by omega) (r+1)
      rw [show center v (r-1) = center v r - 1 by unfold center; omega] at ha
      rw [show center v (r+1) = center v r + 1 by unfold center; omega] at hb
      rw [show n+1+extra v = n+extra v+1 by omega] at h
      rw [urec, show n+2+extra v = n+extra v+2 by omega, tiles, tiles]
      rw [Nat.mul_add, Nat.mul_add]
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

/-- Number of fixed points after appending u+1 zeros to a word
with initial prefix v and n free bits. -/
noncomputable def H (v u n : ℕ) := box v n (fun p => fixed (2^(u+1)*p))

def contribution (v u n : ℕ) :=
  U v n 0 (-((u/2:ℕ):ℤ)) + U v n 2 (2-(((u+1)/2:ℕ):ℤ))

theorem peel (v u n : ℕ) :
    H v u (n+1) = H v (u+1) n + contribution v u n := by
  unfold H contribution U
  rw [← box_add]
  apply box_bisect
  intro p
  have he : 2^(u+1)*(2*p) = 2^(u+1+1)*p := by
    rw [show 2^(u+1+1) = 2*2^(u+1) from Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm 2 (2^_)]
  rw [he]
  congr 1
  rcases (show ∃ k, u = 2*k ∨ u = 2*k+1 from ⟨u/2, by omega⟩) with ⟨k, hk|hk⟩
  · rw [hk, show 2*k/2 = k by omega, show (2*k+1)/2 = k by omega, odd_ones]
  · rw [hk, show (2*k+1)/2 = k by omega, show (2*k+1+1)/2 = k+1 by omega,
      show 2-((k+1:ℕ):ℤ) = 1-(k:ℤ) by omega, show 2*k+1+1 = 2*k+2 by omega, even_ones]

theorem even_box (v n : ℕ) : H v 0 n ≤ box v (n+1) fixed := by
  have hh : box v (n+1) fixed = H v 0 n + box v n (fun p => fixed (2*p+1)) := by
    unfold H
    exact box_bisect _ _ (by intro p; rfl)
  omega

/-- Count below an arbitrary positive upper endpoint, excluded. -/
noncomputable def count (x : ℕ) := tally fixed x

private theorem tally_split (f : ℕ → ℕ) (u v : ℕ) :
    tally f (u+v) = tally f u + tally (fun j => f (u+j)) v := by
  induction v with
  | zero => simp [tally]
  | succ v ih =>
    rw [← Nat.add_assoc, tally, ih, tally]
    omega

theorem count_split (v n : ℕ) :
    count ((v+1)*2^n) = count (v*2^n) + box v n fixed := by
  unfold count box
  rw [Nat.add_mul, Nat.one_mul, tally_split]

theorem count_mono {x y : ℕ} (h : x ≤ y) : count x ≤ count y := by
  obtain ⟨r, hr⟩ : ∃ r, y = x+r := ⟨y-x, by omega⟩
  unfold count
  rw [hr, tally_split]
  omega

#print axioms middle
#print axioms peel
#print axioms count_split

end A382822.Density
