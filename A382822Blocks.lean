import A382822

/-!
OEIS A382822. Exact blocks and inverse permutation for multiplier 3.
Here idx is zero based. position and endpoint are one based as in the OEIS.
This file imports only the original permutation proof, without changing it.
-/

namespace A382822.Blocks

/-- Number of ones in binary. -/
def wt (x : ℕ) : ℕ :=
  if x = 0 then 0 else wt (x/2) + x%2
termination_by x
decreasing_by omega

/-- Number of trailing zero bits. The auxiliary value at zero is zero. -/
def ord (x : ℕ) : ℕ :=
  if x = 0 ∨ x%2 = 1 then 0 else ord (x/2) + 1
termination_by x
decreasing_by omega

private theorem w2 (x : ℕ) : wt (2*x) = wt x := by
  by_cases hx : x = 0
  · rw [hx, Nat.mul_zero]
  · rw [wt, if_neg (by omega), show 2*x/2 = x by omega, show 2*x%2 = 0 by omega, Nat.add_zero]

private theorem w1 (x : ℕ) : wt (2*x+1) = wt x + 1 := by
  rw [wt, if_neg (by omega), show (2*x+1)/2 = x by omega, show (2*x+1)%2 = 1 by omega]

private theorem o2 {x : ℕ} (h : 0 < x) : ord (2*x) = ord x + 1 := by
  rw [ord, if_neg (by omega), show 2*x/2 = x by omega]

private theorem o1 {x : ℕ} (h : x%2 = 1) : ord x = 0 := by
  rw [ord, if_pos (Or.inr h)]

private theorem o3 {x : ℕ} (h : 0 < x) : ord (3*x) = ord x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ho : x%2 = 1
    · rw [o1 ho, o1 (show 3*x%2 = 1 by omega)]
    obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ x = 2*k := ⟨x/2, by omega, by omega⟩
    rw [show 3*(2*k) = 2*(3*k) by omega, o2 (by omega), o2 hk, ih k (by omega) hk]

private theorem weight_step (k : ℕ) : wt (k+1) + ord (k+1) = wt k + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases ho : k%2 = 1
    · obtain ⟨r, rfl⟩ : ∃ r, k = 2*r+1 := ⟨k/2, by omega⟩
      have := ih r (by omega)
      rw [show 2*r+1+1 = 2*(r+1) by omega, w2, o2 (by omega), w1]
      omega
    · obtain ⟨r, rfl⟩ : ∃ r, k = 2*r := ⟨k/2, by omega⟩
      rw [w1, o1 (by omega), w2, Nat.add_zero]

private theorem decomp {x : ℕ} (hx : 0 < x) :
    ∃ q, q%2 = 1 ∧ x = 2^ord x * q := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ho : x%2 = 1
    · exact ⟨x, ho, by rw [o1 ho, Nat.pow_zero, Nat.one_mul]⟩
    obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ x = 2*k := ⟨x/2, by omega, by omega⟩
    obtain ⟨q, hq, eq⟩ := ih k (by omega) hk
    exact ⟨q, hq, by rw [o2 hk, Nat.pow_succ', Nat.mul_assoc, ← eq]⟩

private theorem ord_pos {x : ℕ} (hx : 0 < x) (he : x%2 = 0) : 0 < ord x := by
  rw [ord, if_neg (by omega)]
  omega

/-- Zero based position. -/
noncomputable def idx (x : ℕ) : ℕ :=
  if h : 0 < x then (covers a_rule x h).choose else 0

/-- The inverse permutation with OEIS indices. -/
noncomputable def position (x : ℕ) : ℕ := idx x + 1

private theorem here {x : ℕ} (h : 0 < x) : a (idx x) = x := by
  rw [idx, dif_pos h]
  exact (covers a_rule x h).choose_spec

private theorem locate {n x : ℕ} (h : a n = x) : idx x = n := by
  subst x
  exact injective a_rule (here (main.1 (Set.mem_univ n)))

private theorem idx1 : idx 1 = 0 := locate a_rule.start

private theorem six {x : ℕ} (hx : 0 < x) : idx (6*x) = idx (4*x) + 1 :=
  locate (after_four a_rule (idx (4*x)) x (here (by omega)))

/-- The starting values of the blocks. -/
def Seed (x : ℕ) : Prop := x%2 = 0 ∧ x%3 ≠ 0

private theorem afterOdd {i : ℕ} (ho : a i % 2 = 1) : Seed (a (i+1)) := by
  obtain ⟨⟨hp, he, _⟩, _⟩ := a_rule.odd i ho
  refine ⟨he, ?_⟩
  intro hd
  obtain ⟨k, hk, eq⟩ : ∃ k, 0 < k ∧ a (i+1) = 6*k :=
    ⟨a (i+1)/6, by omega, by omega⟩
  have ha := six hk
  rw [locate eq] at ha
  have hv := here (show 0 < 4*k by omega)
  rw [show idx (4*k) = i by omega] at hv
  omega

private theorem beforeSeed {x : ℕ} (hx : Seed x) :
    ∃ i, idx x = i+1 ∧ a i%2 = 1 := by
  obtain ⟨he, hd⟩ := hx
  have ha := here (show 0 < x by omega)
  cases eq : idx x with
  | zero =>
    rw [eq, a_rule.start] at ha
    omega
  | succ i =>
    refine ⟨i, rfl, ?_⟩
    rw [eq] at ha
    by_contra hn
    obtain ⟨t, ht⟩ : ∃ t, a i = 2*t := ⟨a i/2, by omega⟩
    by_cases hu : Seen a (i+1) t
    · have h := a_rule.triple i t ht hu
      omega
    · have h := a_rule.half i t ht hu
      have hs := after_four a_rule i (t/2) (by omega)
      omega

private theorem lower {x y : ℕ} (hx : Seed x) (hy : 0 < y)
    (he : y%2 = 0) (hlt : y < x) : idx y < idx x := by
  obtain ⟨i, hi, ho⟩ := beforeSeed hx
  have ha := here (show 0 < x by omega)
  rw [hi] at ha
  by_contra hn
  have hf : Free a i y := by
    refine ⟨hy, he, ?_⟩
    rintro ⟨j, hj, hj'⟩
    have := locate hj'
    omega
  have := (a_rule.odd i ho).2 y hf
  omega

theorem seed_order {x y : ℕ} (hx : Seed x) (hy : Seed y) (hlt : x < y) : idx x < idx y :=
  lower hy (by unfold Seed at hx; omega) hx.1 hlt

private theorem seed_lt {x y : ℕ} (hx : Seed x) (hy : Seed y) (hlt : idx x < idx y) :
    x < y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact h
  · rw [h] at hlt
    omega
  · have := seed_order hy hx h
    omega

/-- The next block starts immediately after all ord x even terms and one odd term. -/
theorem next_seed {x y : ℕ} (hx : Seed x) (hy : Seed y) (hlt : x < y)
    (hadj : ∀ t, Seed t → x < t → y ≤ t) : idx y = idx x + ord x + 1 := by
  have hp : 0 < x := by unfold Seed at hx; omega
  obtain ⟨q, hq, he⟩ := decomp hp
  have seg := even_segment a_rule (ord x) (idx x) q hq ((here hp).trans he)
  have st := afterOdd seg.2
  have hz := locate (rfl : a (idx x + ord x + 1) = a (idx x + ord x + 1))
  have hs := hadj _ st (seed_lt hx st (by omega))
  obtain ⟨i, hi, ho⟩ := beforeSeed hy
  have hxy := seed_order hx hy hlt
  have hl : idx x + ord x ≤ i := by
    by_contra hn
    have hh := seg.1 (i-idx x) (by omega)
    rw [show idx x + (i-idx x) = i by omega] at hh
    omega
  rcases Nat.eq_or_lt_of_le hs with hm | hm
  · rw [hm, hz]
  · have := seed_order hy st hm
    omega

private theorem idx2 : idx 2 = 1 := by
  have ho : a 0 % 2 = 1 := by rw [a_rule.start]
  obtain ⟨⟨hp, he, _⟩, hm⟩ := a_rule.odd 0 ho
  have hi := hm 2 ⟨by decide, by decide, by
    rintro ⟨i, hi, ha⟩
    rw [show i = 0 by omega, a_rule.start] at ha
    omega⟩
  exact locate (show a (0+1) = 2 by omega)

/-- The one-based index of the final odd term of a block, calculated
directly from its first term. -/
def endpoint (x : ℕ) : ℕ := x + 2 + wt (x/3) - wt x

private theorem index_identity {x : ℕ} (hx : Seed x) :
    idx x + ord x + wt x = x + 1 + wt (x/3) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h2 : x = 2
    · subst x
      have hw0 : wt 0 = 0 := by rw [wt, if_pos rfl]
      have hw2 := w2 1
      have hw1 := w1 0
      have ho2 := o2 (show 0 < 1 by decide)
      have ho1 := o1 (show 1%2 = 1 by decide)
      change wt 2 = wt 1 at hw2
      change wt 1 = wt 0 + 1 at hw1
      change ord 2 = ord 1 + 1 at ho2
      rw [idx2, show 2/3 = 0 by decide]
      omega
    obtain ⟨he, hn⟩ := hx
    by_cases h4 : x%6 = 4
    · obtain ⟨k, rfl⟩ : ∃ k, x = 6*k+4 := ⟨x/6, by omega⟩
      have hs : Seed (6*k+2) := by unfold Seed; omega
      have h := ih (6*k+2) (by omega) hs
      have hnext := next_seed hs (show Seed (6*k+4) by unfold Seed; omega)
        (by omega) (by intro t ht; unfold Seed at ht; omega)
      have hwt := weight_step (3*k+1)
      rw [show 3*k+1+1=3*k+2 by omega] at hwt
      have hot := o2 (show 0 < 3*k+2 by omega)
      have hw := w2 (3*k+1)
      have hw' := w2 (3*k+2)
      rw [show 2*(3*k+1) = 6*k+2 by omega] at hw
      rw [show 2*(3*k+2) = 6*k+4 by omega] at hw' hot
      rw [show (6*k+2)/3 = 2*k by omega, w2] at h
      rw [show (6*k+4)/3 = 2*k+1 by omega, w1]
      omega
    · obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ x = 6*k+2 :=
        ⟨x/6, by omega, by omega⟩
      have hs : Seed (6*k-2) := by unfold Seed; omega
      have h := ih (6*k-2) (by omega) hs
      have hnext := next_seed hs (show Seed (6*k+2) by unfold Seed; omega)
        (by omega) (by intro t ht; unfold Seed at ht; omega)
      have hwt := weight_step (3*k-1)
      rw [show 3*k-1+1 = 3*k by omega, o3 hk] at hwt
      have hwq := weight_step (2*k-1)
      rw [show 2*k-1+1 = 2*k by omega, o2 hk] at hwq
      have hwc := weight_step (3*k)
      have hot := o2 (show 0 < 3*k+1 by omega)
      have hw := w2 (3*k-1)
      have hw' := w2 (3*k+1)
      rw [show 2*(3*k-1) = 6*k-2 by omega] at hw
      rw [show 2*(3*k+1) = 6*k+2 by omega] at hw' hot
      rw [show (6*k-2)/3 = 2*k-1 by omega] at h
      rw [show (6*k+2)/3 = 2*k by omega]
      omega

theorem endpoint_eq {x : ℕ} (hx : Seed x) : endpoint x = position x + ord x := by
  have := index_identity hx
  unfold endpoint position
  omega

private theorem double_lt {x : ℕ} (hx : 0 < x) : idx (2*x) < idx (4*x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hd : x%3 = 0
    · obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ x = 3*k := ⟨x/3, by omega, by omega⟩
      have hh := ih (2*k) (by omega) (by omega)
      rw [show 2*(2*k) = 4*k by omega] at hh
      rw [show 2*(3*k) = 6*k by omega, show 4*(3*k) = 6*(2*k) by omega,
        six hk, six (by omega)]
      omega
    · exact lower (by unfold Seed; omega) (by omega) (by omega) (by omega)

private theorem odd_source {x : ℕ} (ho : x%2 = 1) (hx : x > 1) :
    idx x = idx (2*x)+1 ∨ ∃ t, x = 3*t ∧ idx x = idx (2*t)+1 := by
  have ha := here (show 0 < x by omega)
  cases eq : idx x with
  | zero =>
    rw [eq, a_rule.start] at ha
    omega
  | succ i =>
    rw [eq] at ha
    by_cases he : a i%2 = 1
    · have h := (afterOdd he).1
      omega
    obtain ⟨t, ht⟩ : ∃ t, a i = 2*t := ⟨a i/2, by omega⟩
    have hh := locate ht
    by_cases hu : Seen a (i+1) t
    · have := a_rule.triple i t ht hu
      exact Or.inr ⟨t, by omega, by omega⟩
    · have := a_rule.half i t ht hu
      left
      rw [show x = t by omega, hh]

private theorem triple_pos {x : ℕ} (hx : 0 < x) (hi : idx x < idx (2*x)) :
    idx (3*x) = idx (2*x)+1 :=
  locate (a_rule.triple _ _ (here (by omega)) ⟨idx x, by omega, here hx⟩)

private theorem pure_pos (s : ℕ) : idx (3^s) < idx (2*3^s) := by
  induction s with
  | zero => rw [Nat.pow_zero, Nat.mul_one, idx1, idx2]; decide
  | succ s ih =>
    have h : 0 < 3^s := Nat.pow_pos (by decide)
    have hh := double_lt h
    rw [Nat.pow_succ', show 2*(3*3^s) = 6*3^s by omega, six h, triple_pos h ih]
    omega

private theorem mixed_pos {q : ℕ} (ho : q%2 = 1) (hq : q > 1) (hn : q%3 ≠ 0) (s : ℕ) :
    idx (3^s*q) = idx (2*(3^s*q))+1 := by
  have hodd : (3^s*q)%2 = 1 := by
    induction s with
    | zero => simpa
    | succ s h => rw [Nat.pow_succ', Nat.mul_assoc]; omega
  induction s with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    rcases odd_source ho hq with h | ⟨t, ht, _⟩
    · exact h
    · omega
  | succ s ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hodd ⊢
    have hp : 0 < 3^s*q := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have he := ih (by omega)
    rcases odd_source hodd (by omega) with h | ⟨t, ht, hi⟩
    · exact h
    · rw [show t = 3^s*q by omega, ← he] at hi
      have hv := here (show 0 < 3*(3^s*q) by omega)
      rw [hi, here hp] at hv
      omega

private theorem even_pos {q : ℕ} (hq : 0 < q) (r s : ℕ) :
    idx (2^(r+1)*(3^s*q)) = idx (2^(r+1+s)*q) + s := by
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    have hz : 0 < 2^r*(3^s*q) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hq)
    have h6 : 2^(r+1)*(3^(s+1)*q) = 6*(2^r*(3^s*q)) := by
      rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_left_comm (2^r) 3]
      omega
    have h4 : 4*(2^r*(3^s*q)) = 2^(r+1+1)*(3^s*q) := by
      rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc]
      omega
    rw [h6, six hz, h4, ih, show r+1+1+s = r+1+(s+1) by omega]
    omega

private theorem pow_ord {q : ℕ} (h : q%2 = 1) (k : ℕ) : ord (2^k*q) = k := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.one_mul, o1 h]
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc,
      o2 (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)), ih]

private theorem pow_seed {q u : ℕ} (h : q%3 ≠ 0) (hu : 0 < u) : Seed (2^u*q) := by
  have hn : ∀ k : ℕ, (2^k*q)%3 ≠ 0 := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Nat.pow_succ', Nat.mul_assoc]
      omega
  refine ⟨?_, hn u⟩
  obtain ⟨k, rfl⟩ : ∃ k, u = k+1 := ⟨u-1, by omega⟩
  rw [Nat.pow_succ', Nat.mul_assoc]
  omega

private theorem pow_seed_one {u : ℕ} (hu : 0 < u) : Seed (2^u) := by
  simpa using pow_seed (show 1%3 ≠ 0 by decide) hu

private theorem ord_two (u : ℕ) : ord (2^u) = u := by
  simpa using pow_ord (show 1%2 = 1 by decide) u

/-- All positive input values are covered by the three inverse formulas
below, except for 1 itself. -/
theorem split_value {x : ℕ} (hx : 0 < x) :
    ∃ r s q : ℕ, q%2 = 1 ∧ q%3 ≠ 0 ∧ x = 2^r * (3^s*q) := by
  obtain ⟨y, hy, he⟩ := decomp hx
  suffices hh : ∀ z : ℕ, z%2 = 1 → ∃ s q : ℕ, q%2 = 1 ∧ q%3 ≠ 0 ∧ z = 3^s*q by
    obtain ⟨s, q, ho, hn, hz⟩ := hh y hy
    exact ⟨ord x, s, q, ho, hn, by rw [← hz, ← he]⟩
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro h
    by_cases hn : z%3 = 0
    · obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ z = 3*k := ⟨z/3, by omega, by omega⟩
      obtain ⟨s, q, ho, hd, heq⟩ := ih k (by omega) (by omega)
      exact ⟨s+1, q, ho, hd, by rw [Nat.pow_succ', Nat.mul_assoc, ← heq]⟩
    · exact ⟨0, z, h, hn, by simp⟩

theorem inverse {x : ℕ} (hx : 0 < x) : oeis (position x) = x := by
  simp [oeis, position, here hx]

theorem even_inverse {q r : ℕ} (ho : q%2 = 1) (hn : q%3 ≠ 0) (hr : 0 < r) (s : ℕ) :
    position (2^r*(3^s*q)) + r = endpoint (2^(r+s)*q) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k+1 := ⟨r-1, by omega⟩
  rw [endpoint_eq (pow_seed hn (by omega)), pow_ord ho]
  unfold position
  rw [even_pos (by omega)]
  omega

theorem odd_power_inverse {u : ℕ} (hu : 0 < u) :
    position (3^u) = endpoint (2^u) := by
  rw [endpoint_eq (pow_seed_one hu), ord_two]
  obtain ⟨s, rfl⟩ : ∃ s, u = s+1 := ⟨u-1, by omega⟩
  have he := even_pos (show 0 < 1 by decide) 0 s
  rw [Nat.mul_one, Nat.mul_one, show 0+1+s = s+1 by omega, show 2^(0+1) = 2 by decide] at he
  unfold position
  rw [Nat.pow_succ', triple_pos (Nat.pow_pos (by decide)) (pure_pos s), he]
  omega

theorem odd_mixed_inverse {q : ℕ} (ho : q%2 = 1) (hq : q > 1) (hn : q%3 ≠ 0) (s : ℕ) :
    position (3^s*q) = endpoint (2^(s+1)*q) := by
  rw [endpoint_eq (pow_seed hn (by omega)), pow_ord ho]
  have he := even_pos (show 0 < q by omega) 0 s
  rw [show 0+1+s = s+1 by omega, show 2^(0+1) = 2 by decide] at he
  unfold position
  rw [mixed_pos ho hq hn s, he]
  omega

/-- The complete block, including its terminal odd value. All subscripts
in this theorem are one based. -/
theorem block {q u : ℕ} (ho : q%2 = 1) (hn : q%3 ≠ 0) (hu : 0 < u) :
    (∀ i < u, oeis (position (2^u*q) + i) = 2^(u-i)*(3^i*q)) ∧
    oeis (position (2^u*q) + u) = (if q = 1 then 3^u else 3^(u-1)*q) := by
  have he := endpoint_eq (pow_seed hn hu)
  rw [pow_ord ho] at he
  constructor
  · intro i hi
    have hh := even_inverse ho hn (show 0 < u-i by omega) i
    rw [show u-i+i = u by omega, he] at hh
    rw [show position (2^u*q)+i = position (2^(u-i)*(3^i*q)) by omega]
    exact inverse (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)))
  · rw [← he]
    by_cases h : q = 1
    · rw [if_pos h, h, Nat.mul_one, ← odd_power_inverse hu]
      exact inverse (Nat.pow_pos (by decide))
    · have hh := odd_mixed_inverse ho (by omega) hn (u-1)
      rw [show u-1+1 = u by omega] at hh
      rw [if_neg h, ← hh]
      exact inverse (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))

private theorem weight_bds (x : ℕ) : wt x ≤ x ∧ (0 < x → 0 < wt x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz : x = 0
    · rw [hz, wt, if_pos rfl]
      omega
    have hh := ih (x/2) (by omega)
    rw [wt, if_neg hz]
    omega

private theorem w_upper (x : ℕ) : wt x ≤ wt (x/2)+1 := by
  by_cases hz : x = 0
  · rw [hz, show 0/2 = 0 by decide]
    omega
  · rw [wt, if_neg hz]
    omega

private theorem w_short (x : ℕ) : 8*wt x ≤ x+24 := by
  have ha := w_upper x
  have hb := w_upper (x/2)
  have hc := w_upper (x/2/2)
  have hd := (weight_bds (x/2/2/2)).1
  omega

private theorem lower_end {e : ℕ} (he : e%2 = 0) : 3*e < 4*endpoint e := by
  have hh := w2 (e/2)
  rw [show 2*(e/2) = e by omega] at hh
  have ha := w_upper (e/2)
  have hb := (weight_bds (e/2/2)).1
  unfold endpoint
  omega

private theorem upper_end {e : ℕ} (he : 0 < e) : 3*endpoint e ≤ 4*e + 3 := by
  have ha := (weight_bds e).2 he
  have hb := (weight_bds (e/3)).1
  unfold endpoint
  omega

private theorem upper_large {e : ℕ} (he : 40 ≤ e) (hw : 2 ≤ wt e) :
    8*endpoint e < 9*e := by
  have := w_short (e/3)
  unfold endpoint
  omega

private theorem w_pow (u q : ℕ) : wt (2^u*q) = wt q := by
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.pow_succ', Nat.mul_assoc, w2, ih]

private theorem ratio {s : ℕ} (hs : 2 ≤ s) : 4 ≤ 2^s ∧ 9*2^s ≤ 4*3^s := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k+2 := ⟨s-2, by omega⟩
  clear hs
  induction k with
  | zero => decide
  | succ k ih =>
    have ha : 2^(k.succ+2) = 2*2^(k+2) := Nat.pow_succ'
    have hb : 3^(k.succ+2) = 3*3^(k+2) := Nat.pow_succ'
    rw [ha, hb]
    omega

private theorem nonfixed_power {s : ℕ} (hs : 2 ≤ s) : position (3^s) < 3^s := by
  have hh := ratio hs
  have := upper_end (show 0 < 2^s by omega)
  rw [odd_power_inverse (by omega)]
  omega

private theorem nonfixed_mixed {q : ℕ} (ho : q%2 = 1) (hq : q > 1) (hn : q%3 ≠ 0) (s : ℕ) :
    position (3^s*q) ≠ 3^s*q := by
  rw [odd_mixed_inverse ho hq hn]
  have hl := lower_end (pow_seed hn (show 0 < s+1 by omega)).1
  cases s with
  | zero =>
    rw [show 2^(0+1) = 2 by decide] at hl ⊢
    rw [Nat.pow_zero, Nat.one_mul]
    omega
  | succ s =>
    cases s with
    | zero =>
      rw [show 2^(0+1+1) = 4 by decide] at hl ⊢
      rw [show 3^1 = 3 by decide]
      omega
    | succ k =>
      have hr := ratio (show 2 ≤ k+1+1 by omega)
      have hb := Nat.mul_le_mul_right q hr.1
      have hh := Nat.mul_le_mul_right q hr.2
      rw [Nat.mul_assoc, Nat.mul_assoc] at hh
      have hw : 2 ≤ wt (2^(k+1+1+1)*q) := by
        have ha := (weight_bds (q/2)).2 (by omega)
        rw [w_pow, wt, if_neg (by omega)]
        omega
      have eq : 2^(k+1+1+1)*q = 2*(2^(k+1+1)*q) := by rw [Nat.pow_succ', Nat.mul_assoc]
      have he : 40 ≤ 2^(k+1+1+1)*q := by
        have h3 : q ≠ 3 := by rintro rfl; exact hn rfl
        have h5 : 5 ≤ q := by omega
        rw [eq]
        omega
      have := upper_large he hw
      rw [eq] at this ⊢
      omega

private theorem fix_iff {x : ℕ} (hx : 0 < x) : oeis x = x ↔ position x = x := by
  constructor
  · intro h
    exact one_based_permutation.2.1 (show 1 ≤ position x by unfold position; omega)
      (show 1 ≤ x by omega) ((inverse hx).trans h.symm)
  · intro h
    have := inverse hx
    rwa [h] at this

/-- Precisely 1 and 3 are odd fixed points, including the initial term. -/
theorem odd_fixed {x : ℕ} (ho : x%2 = 1) : oeis x = x ↔ x = 1 ∨ x = 3 := by
  rw [fix_iff (by omega)]
  constructor
  · intro h
    obtain ⟨r, s, q, hq, hn, he⟩ := split_value (show 0 < x by omega)
    cases r with
    | succ r =>
      rw [Nat.pow_succ', Nat.mul_assoc] at he
      omega
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at he
      rw [he] at h ⊢
      by_cases h1 : q = 1
      · rw [h1, Nat.mul_one] at h ⊢
        by_cases hs : 2 ≤ s
        · have := nonfixed_power hs
          omega
        · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> decide
      · exact False.elim (nonfixed_mixed hq (by omega) hn s h)
  · rintro (rfl | rfl)
    · rw [position, idx1]
    · have h := triple_pos (show 0 < 1 by decide) (by rw [idx1, Nat.mul_one, idx2]; decide)
      rw [Nat.mul_one, Nat.mul_one, idx2] at h
      rw [position, h]

private theorem upper_even {x : ℕ} (hp : 0 < x) (he : x%2 = 0) : 3*position x ≤ 4*x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hd : x%3 = 0
    · obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ x = 6*k := ⟨x/6, by omega, by omega⟩
      have hh := ih (4*k) (by omega) (by omega) (by omega)
      unfold position at hh ⊢
      rw [six hk]
      omega
    · have hh := upper_end hp
      rw [endpoint_eq (show Seed x from ⟨he, hd⟩)] at hh
      have := ord_pos hp he
      omega

/-- All even fixed points are block starts. Their exact test uses two
binary digit sums and the number of trailing zeros. -/
theorem even_fixed {x : ℕ} (hp : 0 < x) (he : x%2 = 0) :
    oeis x = x ↔ x%3 ≠ 0 ∧ ord x + wt x = 2 + wt (x/3) := by
  rw [fix_iff hp]
  by_cases hd : x%3 = 0
  · obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ x = 6*k := ⟨x/6, by omega, by omega⟩
    have hh := upper_even (show 0 < 4*k by omega) (by omega)
    unfold position at hh ⊢
    rw [six hk]
    constructor
    · intro heq
      exfalso
      by_cases h1 : k = 1
      · subst k
        have hs := next_seed (show Seed 2 by unfold Seed; decide)
          (show Seed 4 by unfold Seed; decide) (by decide) (by intro t ht; unfold Seed at ht; omega)
        have ho : ord 2 = 1 := ord_two 1
        rw [idx2, ho] at hs
        rw [Nat.mul_one, Nat.mul_one] at heq
        omega
      · omega
    · intro h
      exact False.elim (h.1 hd)
  · have := index_identity (show Seed x from ⟨he, hd⟩)
    unfold position
    omega

#print axioms next_seed
#print axioms endpoint_eq
#print axioms split_value
#print axioms inverse
#print axioms even_inverse
#print axioms odd_power_inverse
#print axioms odd_mixed_inverse
#print axioms block
#print axioms odd_fixed
#print axioms even_fixed

end A382822.Blocks
