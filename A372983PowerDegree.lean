import A372983PowerEscape

/-!
The explicit threshold is a polynomial with nonnegative coefficients
and degree at most twelve. Arithmetic below uses natural numbers only.
-/

namespace A372983.Power

open A372983.General A372983.Direct

private def Rate (d k a A : ℕ) : Prop := a ≤ A*d^k

variable {d k l a A b B : ℕ}

private theorem Rate.fixed (hd : 1 ≤ d) (v : ℕ) : Rate d k v v := by
  have hh : 1 ≤ d^k := Nat.one_le_pow _ _ hd
  unfold Rate
  simpa using Nat.mul_le_mul_left v hh

private theorem Rate.weaken (h : Rate d k a A) (hd : 1 ≤ d) (hl : k ≤ l) :
    Rate d l a A :=
  Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hl))

private theorem Rate.sum (h : Rate d k a A) (g : Rate d k b B) :
    Rate d k (a+b) (A+B) := by
  unfold Rate
  rw [Nat.add_mul]
  exact Nat.add_le_add h g

private theorem Rate.coeff (h : Rate d k a A) (c : ℕ) :
    Rate d k (c*a) (c*A) := by
  unfold Rate
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c h

private theorem Rate.prod (h : Rate d k a A) (g : Rate d l b B) :
    Rate d (k+l) (a*b) (A*B) := by
  unfold Rate
  calc
    _ ≤ A*d^k*(B*d^l) := Nat.mul_le_mul h g
    _ = _ := by rw [pow_add];ring

private theorem Rate.raise (h : Rate d k a A) (r : ℕ) :
    Rate d (k*r) (a^r) (A^r) := by
  unfold Rate
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left h _

private theorem Rate.cut (h : Rate d k a A) (hd : 1 ≤ d) (C : ℕ) :
    Rate d k (cutoff C a) (cutoff C A) :=
  ((h.coeff C).sum (Rate.fixed hd 3)).coeff 4

private theorem Rate.beginAt (h : Rate d k a A) (hd : 1 ≤ d) (C : ℕ) :
    Rate d (k+k) (start C a) (start C A) :=
  (Rate.fixed hd 12).sum (h.prod (h.cut hd C))

private theorem Rate.three (h : Rate d k a A) (hd : 1 ≤ d) (C : ℕ) :
    Rate d (k+k) (threeTime C a) (threeTime C A) :=
  (h.beginAt hd C).sum ((h.coeff 6).weaken hd (by omega))

private theorem Rate.pair (h : Rate d 2 a A) (hd : 1 ≤ d) (C : ℕ) :
    Rate d 12 (pairTime C a) (pairTime C A) := by
  have hs : Rate d 12 (start C a) (start C A) := (h.beginAt hd C).weaken hd (by decide)
  have ht := ((h.cut hd C).raise 3).three hd C
  exact (hs.sum ht).sum ((h.coeff 6).weaken hd (by decide))

private theorem Rate.gap (h : Rate d 1 a A) (hd : 1 ≤ d) (C Q : ℕ) :
    Rate d 12 (gapTime C Q a) (gapTime C Q A) := by
  have hp := (h.prod (h.sum h)).pair hd C
  have h1 := h.sum (Rate.fixed hd 1)
  have hf : Rate d 2 (fill Q a) (fill Q A) :=
    (h.weaken hd (by decide)).sum ((h1.coeff Q).prod h1)
  have ht := ((h.prod h).prod hf).three hd C
  exact hp.sum (ht.weaken hd (by decide))

theorem degree_twelve (C Q D : ℕ) (hd : 1 ≤ D) :
    escapeTime C Q D ≤ escapeTime C Q 1 * D^12 := by
  have h : Rate D 1 D 1 := by simp [Rate]
  have hg := (h.cut hd C).gap hd C Q
  have hs : Rate D 12 (singleTime C Q D) (singleTime C Q 1) :=
    ((h.beginAt hd C).weaken hd (by decide)).sum hg
  exact (hs.sum ((hs.coeff C).coeff 6)).sum (Rate.fixed hd 1)

theorem power_lower {u : ℕ → ℕ} (h : Law u) (n : ℕ) :
    n < escapeTime (initialBound u) (initialCap u) 1 * (u n)^12 := by
  have he : n < escapeTime (initialBound u) (initialCap u) (u n) :=
    lt_of_not_ge (fun hh => (Nat.lt_irrefl _ (escapes h _ _ hh)))
  exact he.trans_le (degree_twelve _ _ _ (h.pos n))

theorem power_upper {u : ℕ → ℕ} (h : Law u) (n : ℕ) (hn : 4 ≤ n) :
    (u n)^12 ≤ escapeTime (initialBound u) (initialCap u) 1 *
      (initialBound u)^12 * n^11 := by
  let t := n-3
  let R := escapeTime (initialBound u) (initialCap u) 1
  let C := initialBound u
  have hl : t < R*(u t)^12 := power_lower h t
  have hp : u n*u t ≤ C*t := by
    have := (bound h).prod t 0 (by unfold t;omega) (by decide)
    rwa [Nat.add_zero,show t+3=n by unfold t;omega,Nat.mul_comm (u t)] at this
  have hv := h.pos t
  refine Nat.le_of_mul_le_mul_right
    (show (u n)^12*(u t)^12 ≤ R*C^12*n^11*(u t)^12 from ?_) (by positivity)
  calc
    _ = (u n*u t)^12 := (mul_pow _ _ _).symm
    _ ≤ (C*t)^12 := Nat.pow_le_pow_left hp _
    _ = C^12*t^11*t := by ring
    _ ≤ C^12*t^11*(R*(u t)^12) := Nat.mul_le_mul_left _ hl.le
    _ = R*C^12*t^11*(u t)^12 := by ring
    _ ≤ _ := Nat.mul_le_mul_right
      _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t ≤ n by unfold t;omega) _))

/-- The constants use only the first three values and the value forced at index four. -/
theorem power_bounds (f : ℕ → ℕ)
    (hr : ∀ n : ℕ, 4 ≤ n →
      f n = (f (n-1)+f (n-2)+n)/(f (n-3)+1))
    (n : ℕ) (hn : 4 ≤ n) :
    n < threshold f 1 * (f n+1)^12 ∧
    (f n+1)^12 ≤ threshold f 1 * (initialBound (plusOne (normalized f)))^12 * n^11 := by
  have hr' : A372983.Family.Rec (normalized f) := by
    intro i hi
    simp only [normalized,if_neg (show i ≠ 0 by omega),if_neg (show i-1 ≠ 0 by omega),
      if_neg (show i-2 ≠ 0 by omega),if_neg (show i-3 ≠ 0 by omega)]
    exact hr i hi
  have hu := law_of_rec hr'
  have he : plusOne (normalized f) n = f n+1 := by
    unfold plusOne normalized
    rw [if_neg (show n ≠ 0 by omega)]
  have hl := power_lower hu n
  have hh := power_upper hu n hn
  rw [he] at hl hh
  exact ⟨hl,hh⟩




end A372983.Power
