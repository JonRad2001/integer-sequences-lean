import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate

/-!
Greedy division with a general fallback, extending the rule of OEIS A382822.
Indices start at zero. The sequence starts at one. From a nonmultiple of B
take the least unused positive multiple of B. From B*t take t if new, and
F t otherwise. There is deliberately no freshness check in the last case.

* For expanding, injective F commuting with multiplication by B, the sequence
  is a permutation exactly when no positive orbit meets a higher B-power
  multiple of its own starting point.
* For F(t) = d*t with positive integer d, this means d > B and the two
  integers have no common positive power.
* Even without growth or injectivity, the exact coverage criterion is the
  absence of F^[r] x = B^s*x with x>0 and s ≥ r ≥ 1.
-/

namespace GreedyDivision

def Seen (a : ℕ → ℕ) (n x : ℕ) : Prop := ∃ i < n, a i = x

def Free (B : ℕ) (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  0 < x ∧ B ∣ x ∧ ¬ Seen a (n+1) x

structure Rule (B : ℕ) (F a : ℕ → ℕ) : Prop where
  start : a 0 = 1
  reset : ∀ n, ¬ B ∣ a n →
    Free B a n (a (n+1)) ∧ ∀ x, Free B a n x → a (n+1) ≤ x
  divide : ∀ n t, a n = B * t → ¬ Seen a (n+1) t → a (n+1) = t
  fallback : ∀ n t, a n = B * t → Seen a (n+1) t → a (n+1) = F t

def Permutation (a : ℕ → ℕ) : Prop := Set.BijOn a Set.univ {x | 0 < x}

structure Homogeneous (B : ℕ) (F : ℕ → ℕ) : Prop where
  base : 2 ≤ B
  positive : ∀ t, 0 < t → 0 < F t
  commute : ∀ t, 0 < t → F (B*t) = B*F t

structure Expanding (B : ℕ) (F : ℕ → ℕ) : Prop where
  base : 2 ≤ B
  growth : ∀ t, 0 < t → B*t < F t
  single : ∀ x y, 0 < x → 0 < y → F x = F y → x = y
  commute : ∀ t, 0 < t → F (B*t) = B*F t

def Resonates (B : ℕ) (F : ℕ → ℕ) : Prop :=
  ∃ x r s : ℕ, 0 < x ∧ 0 < r ∧ 0 < s ∧ F^[r] x = B^s*x

def Obstruction (B : ℕ) (F : ℕ → ℕ) : Prop :=
  ∃ x r s : ℕ, 0 < x ∧ 0 < r ∧ r ≤ s ∧ F^[r] x = B^s*x

def Covers (a : ℕ → ℕ) : Prop := ∀ x, 0 < x → ∃ j, a j = x

variable {B : ℕ} {F a : ℕ → ℕ}

theorem Expanding.homogeneous (g : Expanding B F) : Homogeneous B F :=
  ⟨g.base, fun t ht => Nat.lt_of_le_of_lt (Nat.zero_le _) (g.growth t ht), g.commute⟩

private theorem Homogeneous.bp (g : Homogeneous B F) : 0 < B :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) g.base

private theorem factor_pos {t n : ℕ} (hn : 0 < n) (eq : n = B*t) : 0 < t := by
  by_contra ht
  rw [show t = 0 by omega, Nat.mul_zero] at eq
  omega


private theorem Seen.extend {i j x : ℕ} (h : Seen a i x) (hij : i ≤ j) :
    Seen a j x := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, by omega, he⟩

private theorem prefix_bound (a : ℕ → ℕ) (n : ℕ) :
    ∃ M, ∀ i < n, a i ≤ M :=
  ⟨Finset.univ.sup (fun i : Fin n => a i.val), fun i hi =>
    Finset.le_sup (f := fun i : Fin n => a i.val) (Finset.mem_univ ⟨i,hi⟩)⟩

section Construction
open scoped Classical

private def Candidate (B : ℕ) {m : ℕ} (f : Fin m → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ B ∣ x ∧ ¬ ∃ i, f i = x

private theorem candidate_exists (hB : 2 ≤ B) {m : ℕ} (f : Fin m → ℕ) :
    ∃ x, Candidate B f x := by
  let M := Finset.univ.sup f
  have big : M+1 ≤ B*(M+1) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨B*(M+1), by omega, ⟨_, rfl⟩, ?_⟩
  rintro ⟨i, hi⟩
  have h : f i ≤ M := Finset.le_sup (f := f) (Finset.mem_univ i)
  omega

private noncomputable def step (hB : 2 ≤ B) (F : ℕ → ℕ) (v : ℕ)
    {m : ℕ} (f : Fin m → ℕ) : ℕ :=
  if B ∣ v then
    if ∃ i, f i = v / B then F (v / B) else v / B
  else Nat.find (candidate_exists hB f)

noncomputable def sequence (hB : 2 ≤ B) (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => step hB F (sequence hB F n) (fun i : Fin (n+1) => sequence hB F i.val)
termination_by n => n
decreasing_by all_goals omega

private theorem finite_seen (a : ℕ → ℕ) (n x : ℕ) :
    (∃ i : Fin (n+1), a i.val = x) ↔ Seen a (n+1) x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, hi⟩, he⟩

private theorem finite_free (a : ℕ → ℕ) (B n x : ℕ) :
    Candidate B (fun i : Fin (n+1) => a i.val) x ↔ Free B a n x := by
  unfold Candidate Free
  rw [finite_seen]

theorem sequence_rule (hB : 2 ≤ B) (F : ℕ → ℕ) : Rule B F (sequence hB F) := by
  have bp : 0 < B := by omega
  constructor
  · rw [sequence]
  · intro n hn
    rw [sequence, step, if_neg hn]
    exact ⟨(finite_free _ _ _ _).mp (Nat.find_spec _),
      fun x hx => Nat.find_min' _ ((finite_free _ _ _ x).mpr hx)⟩
  · intro n t he hn
    have div : B ∣ sequence hB F n := ⟨t, he⟩
    rw [sequence, step, if_pos div, he, Nat.mul_div_cancel_left _ bp, if_neg]
    exact fun hh => hn ((finite_seen _ n t).mp hh)
  · intro n t he hn
    have div : B ∣ sequence hB F n := ⟨t, he⟩
    rw [sequence, step, if_pos div, he, Nat.mul_div_cancel_left _ bp, if_pos]
    exact (finite_seen _ n t).mpr hn

end Construction

/-- Each prefix determines the next term uniquely. -/
theorem unique {c : ℕ → ℕ} (h : Rule B F a) (g : Rule B F c) : a = c := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h.start.trans g.start.symm
    | succ n =>
      have he := ih n (by omega)
      have hs (x : ℕ) : Seen a (n+1) x ↔ Seen c (n+1) x := by
        constructor
        · rintro ⟨i, hi, hx⟩
          exact ⟨i, hi, (ih i hi).symm.trans hx⟩
        · rintro ⟨i, hi, hx⟩
          exact ⟨i, hi, (ih i hi).trans hx⟩
      by_cases div : B ∣ a n
      · obtain ⟨t, ht⟩ := div
        have hc := he.symm.trans ht
        by_cases hu : Seen a (n+1) t
        · exact (h.fallback n t ht hu).trans (g.fallback n t hc ((hs t).mp hu)).symm
        · exact (h.divide n t ht hu).trans
            (g.divide n t hc (fun u => hu ((hs t).mpr u))).symm
      · have d := h.reset n div
        have e := g.reset n (by rwa [← he])
        have hf (x : ℕ) : Free B a n x ↔ Free B c n x := by unfold Free; rw [hs x]
        exact Nat.le_antisymm (d.2 _ ((hf _).mpr e.1)) (e.2 _ ((hf _).mp d.1))

theorem exists_unique (hB : 2 ≤ B) (F : ℕ → ℕ) : ∃! a, Rule B F a :=
  ⟨sequence hB F, sequence_rule hB F, fun _ h => unique h (sequence_rule hB F)⟩

private theorem by_next (h : Rule B F a) (i t : ℕ) (hi : a i = B*t) :
    Seen a (i+2) t := by
  by_cases hu : Seen a (i+1) t
  · exact hu.extend (by omega)
  · exact ⟨i+1, by omega, h.divide i t hi hu⟩

private structure State (B : ℕ) (F a : ℕ → ℕ) (n : ℕ) : Prop where
  pos : 0 < a n
  fresh : ¬ Seen a n (a n)
  back : ∀ r, 0 < r → a n = F r → Seen a n (B*r)

/-- Every value F(r) with positive r has an earlier B*r, whatever the
branch that produced it. This rules out collisions in the fallback. -/
private theorem state (g : Expanding B F) (h : Rule B F a) (n : ℕ) : State B F a n := by
  have hB := g.base
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have he := h.start
      refine ⟨by omega, ?_, ?_⟩
      · rintro ⟨i, hi, _⟩
        omega
      · intro r hr eq
        have := g.growth r hr
        have : B ≤ B*r := Nat.le_mul_of_pos_right _ hr
        omega
    | succ n =>
      have old := ih n (by omega)
      have hp := old.pos
      by_cases dvd : B ∣ a n
      · obtain ⟨t, ht⟩ := dvd
        have pt : 0 < t := by
          by_contra ht'
          rw [show t = 0 by omega, Nat.mul_zero] at ht
          omega
        by_cases hu : Seen a (n+1) t
        · have hv := h.fallback n t ht hu
          constructor
          · have := g.growth t pt
            omega
          · rintro ⟨i, hi, he⟩
            have prev := (ih i hi).back t pt (he.trans hv)
            rw [← ht] at prev
            exact old.fresh (prev.extend (by omega))
          · intro r hr eq
            have e := g.single t r pt hr (hv.symm.trans eq)
            exact ⟨n, by omega, by rw [ht, e]⟩
        · have hv := h.divide n t ht hu
          refine ⟨by omega, by rwa [hv], ?_⟩
          intro r hr eq
          have prev : a n = F (B*r) := by rw [g.commute r hr, ht, ← eq, hv]
          obtain ⟨i, hi, he⟩ := old.back (B*r) (Nat.mul_pos (by omega) hr) prev
          exact (by_next h i (B*r) he).extend (by omega)
      · obtain ⟨⟨hp', _, hf⟩, hmin⟩ := h.reset n dvd
        refine ⟨hp', hf, ?_⟩
        intro r hr eq
        have := g.growth r hr
        by_contra hn
        have hle := hmin (B*r) ⟨Nat.mul_pos (by omega) hr, ⟨_, rfl⟩, hn⟩
        omega

theorem injective (g : Expanding B F) (h : Rule B F a) : Function.Injective a := by
  intro i j he
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((state g h j).fresh ⟨i, hij, he⟩)
  · exact hij
  · exact False.elim ((state g h i).fresh ⟨j, hij, he.symm⟩)


theorem positive (g : Homogeneous B F) (h : Rule B F a) (n : ℕ) : 0 < a n := by
  induction n with
  | zero => rw [h.start]; decide
  | succ n ih =>
    by_cases hd : B ∣ a n
    · obtain ⟨t, ht⟩ := hd
      have pt := factor_pos ih ht
      by_cases hu : Seen a (n+1) t
      · rw [h.fallback n t ht hu]
        exact g.positive t pt
      · rwa [h.divide n t ht hu]
    · exact (h.reset n hd).1.1

private theorem iterate_pos (g : Homogeneous B F) (e x : ℕ) (hx : 0 < x) :
    0 < F^[e] x := by
  induction e with
  | zero => exact hx
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    exact g.positive _ ih

private theorem scale (g : Homogeneous B F) (e x : ℕ) (hx : 0 < x) :
    F (B^e*x) = B^e*F x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, g.commute _ (Nat.mul_pos (Nat.pow_pos g.bp) hx),
      ih, Nat.mul_assoc]

/-- On a segment of multiples, after k steps the denominator is B^k
and the numerator is obtained by iterating F once per fallback. -/
private theorem tail_identity (g : Homogeneous B F) (h : Rule B F a) (s : ℕ)
    (hs : ∀ i ≥ s, B ∣ a i) (p : ℕ) (hp : s ≤ p) (k : ℕ) :
    ∃ e ≤ k, B^k * a (p+k) = F^[e] (a p) := by
  induction k with
  | zero => exact ⟨0, by omega, by simp⟩
  | succ k ih =>
    obtain ⟨e, hle, he⟩ := ih
    obtain ⟨t, ht⟩ := hs (p+k) (by omega)
    have pt := factor_pos (positive g h _) ht
    rw [ht] at he
    rw [Nat.pow_succ, show p+k.succ = p+k+1 by omega, Nat.mul_assoc]
    by_cases hu : Seen a (p+k+1) t
    · refine ⟨e+1, by omega, ?_⟩
      rw [h.fallback _ _ ht hu, Function.iterate_succ_apply', ← he,
        scale g _ _ (Nat.mul_pos g.bp pt), g.commute _ pt]
    · exact ⟨e, by omega, by rwa [h.divide _ _ ht hu]⟩
private theorem larger_power (hB : 2 ≤ B) (k x : ℕ) (hx : 0 < x) :
    x < B^(k+1)*x := by
  have hb : 0 < B := by omega
  have he : B ≤ B^(k+1) := by
    simpa using Nat.pow_le_pow_right (n := B) hb (show 1 ≤ k+1 by omega)
  simpa using Nat.mul_lt_mul_of_pos_right (show 1 < B^(k+1) by omega) hx


private theorem no_return (g : Homogeneous B F) (nr : ¬ Obstruction B F)
    {x e k : ℕ} (hx : 0 < x) (hk : 0 < k) (hle : e ≤ k)
    (eq : B^k*x = F^[e] x) : False := by
  cases e with
  | zero =>
    rw [Function.iterate_zero_apply] at eq
    cases k with
    | zero => omega
    | succ k => exact (larger_power g.base _ _ hx).ne eq.symm
  | succ e => exact nr ⟨x, e+1, k, hx, by omega, hle, eq.symm⟩

/-- If there is no obstruction, a tail consisting of multiples alone
could not hit a value twice. -/
private theorem tail_distinct (g : Homogeneous B F) (nr : ¬ Obstruction B F)
    (h : Rule B F a) (s : ℕ) (hs : ∀ i ≥ s, B ∣ a i) (p j : ℕ) (hp : s ≤ p)
    (hj : p < j) : a p ≠ a j := by
  intro eq
  obtain ⟨e, hle, he⟩ := tail_identity g h s hs p hp (j-p)
  rw [show p + (j-p) = j by omega, ← eq] at he
  exact no_return g nr (positive g h p) (by omega) hle he

private theorem eventually_above (g : Homogeneous B F) (h : Rule B F a)
    (s : ℕ) (distinct : ∀ p j, s ≤ p → p < j → a p ≠ a j) (x : ℕ) :
    ∃ start, ∀ i ≥ start, x < a i := by
  induction x with
  | zero => exact ⟨0, fun i _ => positive g h i⟩
  | succ x ih =>
    obtain ⟨m, hm⟩ := ih
    by_cases occ : ∃ i ≥ s, a i = x+1
    · obtain ⟨j, hj, eq⟩ := occ
      refine ⟨m+j+1, ?_⟩
      intro i hi
      have hi' := hm i (by omega)
      have hne := distinct j i hj (by omega)
      omega
    · refine ⟨s+m, ?_⟩
      intro i hi
      have hi' := hm i (by omega)
      have hne : a i ≠ x+1 := fun eq => occ ⟨i, by omega, eq⟩
      omega

theorem later_reset (g : Homogeneous B F) (nr : ¬ Obstruction B F)
    (h : Rule B F a) (s : ℕ) : ∃ i ≥ s, ¬ B ∣ a i := by
  by_contra hn
  have hs : ∀ i ≥ s, B ∣ a i := by
    intro i hi
    by_contra bad
    exact hn ⟨i, hi, bad⟩
  have far := eventually_above g h s (tail_distinct g nr h s hs)
  obtain ⟨M, hM⟩ := prefix_bound a s
  obtain ⟨N, hN⟩ := far (B*M)
  have decrease : ∀ i ≥ s+N, a (i+1) ≤ a i := by
    intro i hi
    obtain ⟨t, ht⟩ := hs i (by omega)
    by_cases hu : Seen a (i+1) t
    · obtain ⟨p, hp, he⟩ := hu
      have hp' : s ≤ p := by
        by_contra small
        have hle := Nat.mul_le_mul_left B (hM p (by omega))
        rw [he, ← ht] at hle
        exact Nat.not_lt_of_ge hle (hN i (by omega))
      obtain ⟨e, hle, hh⟩ := tail_identity g h s hs p hp' (i-p)
      rw [show p + (i-p) = i by omega, ht, ← he, ← Nat.mul_assoc,
        ← Nat.pow_succ] at hh
      exact False.elim (no_return g nr (positive g h p) (by omega) (by omega) hh)
    · rw [h.divide _ _ ht hu, ht]
      exact Nat.le_mul_of_pos_left _ g.bp
  have bound : ∀ k, a (s+N+k) ≤ a (s+N) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.le_trans (decrease (s+N+k) (by omega)) ih
  obtain ⟨j, hj⟩ := far (a (s+N))
  exact Nat.not_lt_of_ge (bound j) (hj (s+N+j) (by omega))

/-- Successive greedy choices grow strictly, even when other values repeat. -/
private theorem resets_unbounded (g : Homogeneous B F) (h : Rule B F a)
    (nr : ¬ Obstruction B F) (x : ℕ) : ∃ n, (¬ B ∣ a n) ∧ x < a (n+1) := by
  induction x with
  | zero =>
    obtain ⟨i, _, hi⟩ := later_reset g nr h 0
    exact ⟨i, hi, positive g h (i+1)⟩
  | succ x ih =>
    obtain ⟨n, hn, hx⟩ := ih
    obtain ⟨m, hnm, hm⟩ := later_reset g nr h (n+1)
    obtain ⟨⟨pm, dm, fm⟩, _⟩ := h.reset m hm
    have le := (h.reset n hn).2 (a (m+1))
      ⟨pm, dm, fun occ => fm (occ.extend (by omega))⟩
    have ne : a (n+1) ≠ a (m+1) := fun eq => fm ⟨n+1, by omega, eq⟩
    exact ⟨m, hm, by omega⟩

theorem covers_of_no_obstruction (g : Homogeneous B F) (h : Rule B F a)
    (nr : ¬ Obstruction B F) : Covers a := by
  intro x hx
  obtain ⟨j, ho, big⟩ := resets_unbounded g h nr (B*x)
  have visited : Seen a (j+1) (B*x) := by
    by_contra hn
    have hle := (h.reset j ho).2 (B*x) ⟨Nat.mul_pos g.bp hx, ⟨x, rfl⟩, hn⟩
    omega
  obtain ⟨i, _, he⟩ := visited
  obtain ⟨p, _, hp⟩ := by_next h i x he
  exact ⟨p, hp⟩

/-- Any finite initial interval of positive values has appeared by some
finite time, if all positive values occur. -/
private theorem covered_prefix (ha : Covers a) (K : ℕ) :
    ∃ n, ∀ x, 0 < x → x ≤ K → Seen a n x := by
  induction K with
  | zero => exact ⟨0, fun x px le => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨j, hj⟩ := ha (k+1) (by omega)
    refine ⟨n+j+1, ?_⟩
    intro x px le
    by_cases small : x ≤ k
    · exact (hn x px small).extend (by omega)
    · exact ⟨j, by omega, by omega⟩

private theorem later_hit (ha : Covers a) (hb : 2 ≤ B) (N : ℕ) :
    ∃ m ≥ N, ¬ B ∣ a m := by
  obtain ⟨M, hM⟩ := prefix_bound a N
  · have bpos : 0 < B := by omega
    obtain ⟨m, hm⟩ := ha (B*(M+1)+1) (by omega)
    have big := Nat.le_mul_of_pos_left (M+1) bpos
    have le : N ≤ m := by
      by_contra ht
      have := hM m (by omega)
      omega
    refine ⟨m, le, ?_⟩
    rw [hm, Nat.dvd_add_right (show B ∣ B*(M+1) from ⟨_,rfl⟩)]
    intro dvd
    have := Nat.le_of_dvd (by decide : 0 < 1) dvd
    omega

/-- Stable region associated with an obstruction. The cutoff q+j ≥ r
uses only addition, even when F has no growth or injectivity property. -/
private def High (B : ℕ) (F : ℕ → ℕ) (x r z : ℕ) : Prop :=
  ∃ j q : ℕ, j < r ∧ r ≤ q+j ∧ z = B^q * F^[j] x

private theorem high_dvd {x r z : ℕ} (hz : High B F x r z) : B ∣ z := by
  obtain ⟨j, q, hj, hq, eq⟩ := hz
  cases q with
  | zero => omega
  | succ q =>
    rw [eq, Nat.pow_succ', Nat.mul_assoc]
    exact ⟨_, rfl⟩

private theorem no_coverage (g : Homogeneous B F) (h : Rule B F a)
    (obs : Obstruction B F) : ¬ Covers a := by
  rintro cover
  obtain ⟨x, r, s, px, pr, hrs, ret⟩ := obs
  obtain ⟨M, hM⟩ := prefix_bound (fun j => F^[j] x) r
  obtain ⟨N, hN⟩ := covered_prefix cover (B^r * M)
  have closed : ∀ i ≥ N, High B F x r (a i) → High B F x r (a (i+1)) := by
    rintro i hi ⟨j, q, hj, hq, eq⟩
    cases q with
    | zero => omega
    | succ q =>
      rw [Nat.pow_succ', Nat.mul_assoc] at eq
      have pj := iterate_pos g j x px
      by_cases used : Seen a (i+1) (B^q * F^[j] x)
      · rw [h.fallback _ _ eq used, scale g _ _ pj, ← Function.iterate_succ_apply' F j x]
        by_cases last : j.succ = r
        · refine ⟨0, q+s, pr, by omega, ?_⟩
          rw [last, ret, Nat.pow_add, Function.iterate_zero_apply, Nat.mul_assoc]
        · exact ⟨j+1, q, by omega, by omega, rfl⟩
      · rw [h.divide _ _ eq used]
        refine ⟨j, q, hj, ?_, rfl⟩
        by_contra small
        have le : B^q * F^[j] x ≤ B^r * M :=
          Nat.mul_le_mul (Nat.pow_le_pow_right g.bp (by omega)) (hM j hj)
        exact used ((hN _ (Nat.mul_pos (Nat.pow_pos g.bp) pj) le).extend (by omega))
  obtain ⟨L, hL⟩ := prefix_bound a N
  let k := r+L
  have large : L < B^k*x := by
    have le : 2^k ≤ B^k := Nat.pow_le_pow_left g.base k
    have lt : k < 2^k := Nat.lt_two_pow_self
    have := Nat.le_mul_of_pos_right (B^k) px
    omega
  obtain ⟨n, hn⟩ := cover (B^k*x) (by omega)
  have after : N ≤ n := by
    by_contra small
    have := hL n (by omega)
    omega
  have tail : ∀ t, High B F x r (a (n+t)) := by
    intro t
    induction t with
    | zero => exact ⟨0, k, pr, by omega, hn⟩
    | succ t ih => exact closed (n+t) (by omega) ih
  obtain ⟨m, hm, nd⟩ := later_hit (B := B) cover g.base n
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact nd (high_dvd (tail t))

/-- The exact coverage criterion. Neither injectivity nor growth of F
is required here. -/
theorem coverage (g : Homogeneous B F) (h : Rule B F a) :
    Covers a ↔ ¬ Obstruction B F :=
  ⟨fun ha obs => no_coverage g h obs ha, covers_of_no_obstruction g h⟩

private theorem iter_growth (g : Expanding B F) (x : ℕ) (px : 0 < x) (r : ℕ) :
    B^(r+1)*x < F^[r+1] x := by
  induction r with
  | zero => simpa using g.growth x px
  | succ r ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, Function.iterate_succ_apply']
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left ih g.homogeneous.bp)
      (g.growth _ (iterate_pos g.homogeneous _ _ px))

private theorem obstruction_iff (g : Expanding B F) :
    Obstruction B F ↔ Resonates B F := by
  constructor
  · rintro ⟨x, r, s, px, pr, hrs, ret⟩
    exact ⟨x,r,s,px,pr,by omega,ret⟩
  · rintro ⟨x, r, s, px, pr, _, ret⟩
    refine ⟨x,r,s,px,pr,?_,ret⟩
    by_contra small
    cases r with
    | zero => omega
    | succ r =>
      have lt := iter_growth g x px r
      rw [ret] at lt
      exact Nat.not_lt_of_ge
        (Nat.mul_le_mul_right x (Nat.pow_le_pow_right g.homogeneous.bp (by omega))) lt

private theorem permutation_iff (g : Homogeneous B F) (h : Rule B F a) :
    Permutation a ↔ Function.Injective a ∧ Covers a := by
  constructor
  · intro hm
    refine ⟨fun i j he => hm.2.1 (Set.mem_univ i) (Set.mem_univ j) he, ?_⟩
    intro x hx
    obtain ⟨i, _, hi⟩ := hm.2.2 (show x ∈ {y : ℕ | 0 < y} from hx)
    exact ⟨i, hi⟩
  · rintro ⟨hi, ha⟩
    refine ⟨fun i _ => positive g h i, hi.injOn, ?_⟩
    intro x hx
    obtain ⟨i, he⟩ := ha x hx
    exact ⟨i, Set.mem_univ _, he⟩

theorem classification (g : Expanding B F) (h : Rule B F a) :
    Permutation a ↔ ¬ Resonates B F := by
  rw [permutation_iff g.homogeneous h, coverage g.homogeneous h, obstruction_iff g]
  exact ⟨fun v => v.2, fun v => ⟨injective g h, v⟩⟩

section Multiplication

variable {d : ℕ}

private theorem mult_homogeneous (hb : 2 ≤ B) (hd : 0 < d) :
    Homogeneous B (fun t => d*t) :=
  ⟨hb, fun _ pt => Nat.mul_pos hd pt, fun t _ => Nat.mul_left_comm d B t⟩

private theorem mult_expanding (hb : 2 ≤ B) (hd : B < d) :
    Expanding B (fun t => d*t) :=
  ⟨hb, fun _ pt => Nat.mul_lt_mul_of_pos_right hd pt,
    fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) eq,
    fun t _ => Nat.mul_left_comm d B t⟩

private theorem iter_mult (d r x : ℕ) : (fun t => d*t)^[r] x = d^r * x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ', Nat.mul_assoc]

def CommonPower (B d : ℕ) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ d^r = B^s

theorem multiplier_coverage (hb : 2 ≤ B) (hd : 0 < d)
    (h : Rule B (fun t => d*t) a) :
    Covers a ↔ d < B ∨ ¬ CommonPower B d := by
  rw [coverage (mult_homogeneous hb hd) h]
  constructor
  · intro nr
    by_cases sm : d < B
    · exact Or.inl sm
    · right
      rintro ⟨r, s, pr, ps, eq⟩
      have hrs : r ≤ s := by
        by_contra hs
        have lt : B^s < B^r := Nat.pow_lt_pow_right (by omega) (by omega)
        have le : B^r ≤ d^r := Nat.pow_le_pow_left (by omega) r
        omega
      exact nr ⟨1, r, s, by decide, pr, hrs, by rw [iter_mult, eq]⟩
  · intro good
    rintro ⟨x, r, s, px, pr, hrs, eq⟩
    rw [iter_mult] at eq
    have pow := Nat.eq_of_mul_eq_mul_right px eq
    rcases good with sm | nc
    · have lt := Nat.pow_lt_pow_left sm (show r ≠ 0 by omega)
      have le : B^r ≤ B^s := Nat.pow_le_pow_right (by omega) hrs
      omega
    · exact nc ⟨r,s,pr,by omega,pow⟩

/-- For d ≤ B a step from B*t never increases the term. Hence every
strictly smaller positive multiple was seen before reaching any height. -/
private theorem smaller_seen (hb : 2 ≤ B) (hd : d ≤ B)
    (h : Rule B (fun t => d*t) a) (x : ℕ) (px : 0 < x)
    (n : ℕ) (lt : B*x < a n) : Seen a n (B*x) := by
  have bp : 0 < B := by omega
  induction n with
  | zero =>
    have := Nat.le_mul_of_pos_right B px
    rw [h.start] at lt
    omega
  | succ n ih =>
    by_cases div : B ∣ a n
    · obtain ⟨t, ht⟩ := div
      have le : a (n+1) ≤ a n := by
        by_cases used : Seen a (n+1) t
        · rw [h.fallback n t ht used, ht]
          exact Nat.mul_le_mul_right t hd
        · rw [h.divide n t ht used, ht]
          exact Nat.le_mul_of_pos_left _ bp
      exact (ih (Nat.lt_of_lt_of_le lt le)).extend (by omega)
    · by_contra hn
      have := (h.reset n div).2 (B*x) ⟨Nat.mul_pos bp px, ⟨x, rfl⟩, hn⟩
      omega

private theorem first_multiple (hb : 2 ≤ B) (h : Rule B F a) : a 1 = B := by
  have nd : ¬ B ∣ a 0 := by
    rw [h.start]
    intro bad
    have := Nat.le_of_dvd (by decide : 0 < 1) bad
    omega
  obtain ⟨⟨pa, da, _⟩, least⟩ := h.reset 0 nd
  have ge : B ≤ a 1 := Nat.le_of_dvd pa da
  have le : a 1 ≤ B := by
    apply least B
    refine ⟨by omega, Nat.dvd_refl _, ?_⟩
    rintro ⟨i, hi, he⟩
    rw [show i = 0 by omega, h.start] at he
    omega
  omega

theorem multiplier_injective (hb : 2 ≤ B) (hd : 0 < d)
    (h : Rule B (fun t => d*t) a) : Function.Injective a ↔ B < d := by
  constructor
  · intro inj
    by_contra small
    rcases Nat.eq_or_lt_of_le (show d ≤ B by omega) with eq | lt
    · have step := h.fallback 1 1 (by simpa using first_multiple hb h)
        ⟨0, by omega, h.start⟩
      have := inj (show a (1+1) = a 1 by rw [step, first_multiple hb h, Nat.mul_one, eq])
      omega
    · have surj := (multiplier_coverage hb hd h).mpr (Or.inl lt)
      have bp : 0 < B := by omega
      obtain ⟨i, hi⟩ := surj (B*B) (Nat.mul_pos bp bp)
      have got : Seen a i B := by
        have := smaller_seen hb (Nat.le_of_lt lt) h 1 (by decide) i (by
          rw [hi]
          exact Nat.mul_lt_mul_of_pos_left (by omega) bp)
        simpa using this
      have value : a (i+1) = B*d := by
        rw [h.fallback _ _ hi (got.extend (by omega)), Nat.mul_comm]
      obtain ⟨j, hj, he⟩ := smaller_seen hb (Nat.le_of_lt lt) h d hd i (by
        rw [hi]
        exact Nat.mul_lt_mul_of_pos_left lt bp)
      have := inj (he.trans value.symm)
      omega
  · intro gt
    exact injective (mult_expanding hb gt) h

/-- All positive integer divisors and multipliers are classified. -/
theorem multiplier_classification (hb : 2 ≤ B) (hd : 0 < d)
    (h : Rule B (fun t => d*t) a) :
    Permutation a ↔ B < d ∧ ¬ CommonPower B d := by
  rw [permutation_iff (mult_homogeneous hb hd) h, multiplier_injective hb hd h,
      multiplier_coverage hb hd h]
  constructor
  · rintro ⟨gt, lt | nc⟩
    · omega
    · exact ⟨gt, nc⟩
  · rintro ⟨gt, nc⟩
    exact ⟨gt, Or.inr nc⟩

theorem main (B d : ℕ) (hb : 2 ≤ B) (hd : 0 < d) :
    Set.BijOn (sequence hb (fun t => d*t)) Set.univ {x | 0 < x} ↔
      B < d ∧ ¬ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ d^r = B^s :=
  multiplier_classification hb hd (sequence_rule hb (fun t => d*t))

end Multiplication

#print axioms sequence_rule
#print axioms exists_unique
#print axioms coverage
#print axioms injective
#print axioms classification
#print axioms multiplier_coverage
#print axioms multiplier_injective
#print axioms multiplier_classification
#print axioms main


end GreedyDivision
