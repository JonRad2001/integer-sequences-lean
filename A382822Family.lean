import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
A one-parameter family extending OEIS A382822, https://oeis.org/A382822.
After 2t take t if new, otherwise d*t. The odd-term rule is unchanged.

Main classification: for a positive integer d, this is a permutation of the
positive integers if and only if d is not a power of two. In particular
the original conjecture is the case d = 3. This generalization is independent
of a Left to Solve statement. Lean uses indices from zero.
-/

namespace A382822Family

/-- Seen strictly before index n. -/
def Seen (a : ℕ → ℕ) (n x : ℕ) : Prop := ∃ i < n, a i = x

/-- The current term at n is included among the already used values. -/
def Free (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ ¬Seen a (n + 1) x

structure Rule (d : ℕ) (a : ℕ → ℕ) : Prop where
  start : a 0 = 1
  odd : ∀ n, a n % 2 = 1 →
    Free a n (a (n + 1)) ∧ ∀ x, Free a n x → a (n + 1) ≤ x
  half : ∀ n t, a n = 2 * t → ¬Seen a (n + 1) t → a (n + 1) = t
  triple : ∀ n t, a n = 2 * t → Seen a (n + 1) t → a (n + 1) = d * t

section Construction
open scoped Classical

private def Candidate {m : ℕ} (f : Fin m → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ ¬∃ i, f i = x

private theorem candidate_exists {m : ℕ} (f : Fin m → ℕ) : ∃ x, Candidate f x := by
  let b := Finset.univ.sup f
  refine ⟨2 * b + 2, by omega, by omega, ?_⟩
  rintro ⟨i, hi⟩
  have h : f i ≤ b := Finset.le_sup (f := f) (Finset.mem_univ i)
  omega

private noncomputable def nextTerm {m : ℕ} (d v : ℕ) (f : Fin m → ℕ) : ℕ :=
  if v % 2 = 1 then Nat.find (candidate_exists f)
  else if ∃ i, f i = v / 2 then d * (v / 2) else v / 2

/-- The recursively defined generalized sequence with zero-based indices. -/
noncomputable def a (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => nextTerm d (a d n) (fun i : Fin (n + 1) => a d i.val)
termination_by n => n
decreasing_by all_goals omega

variable {d : ℕ}

private theorem finite_seen (n x : ℕ) :
    (∃ i : Fin (n+1), a d i.val = x) ↔ Seen (a d) (n+1) x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, hi⟩, he⟩

private theorem finite_free (n x : ℕ) :
    Candidate (fun i : Fin (n+1) => a d i.val) x ↔ Free (a d) n x := by
  unfold Candidate Free
  rw [finite_seen]

theorem a_rule (d : ℕ) : Rule d (a d) := by
  constructor
  · rw [a]
  · intro n hn
    have hs : a d (n+1) = Nat.find (candidate_exists (fun i : Fin (n+1) => a d i.val)) := by
      rw [a, nextTerm, if_pos hn]
    rw [hs]
    exact ⟨(finite_free (d := d) n _).mp (Nat.find_spec _),
      fun x hx => Nat.find_min' _ ((finite_free (d := d) n x).mpr hx)⟩
  · intro n t he hn
    have h : a d n % 2 ≠ 1 := by omega
    rw [a, nextTerm, if_neg h, show a d n / 2 = t by omega, if_neg]
    exact fun hh => hn ((finite_seen (d := d) n t).mp hh)
  · intro n t he hn
    have h : a d n % 2 ≠ 1 := by omega
    rw [a, nextTerm, if_neg h, show a d n / 2 = t by omega, if_pos]
    exact (finite_seen (d := d) n t).mpr hn

end Construction

variable {d : ℕ} {b : ℕ → ℕ}

private theorem Seen.extend {i j x : ℕ} (h : Seen b i x) (hij : i ≤ j) :
    Seen b j x := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, by omega, he⟩


/-- Powers of two include 1. -/
def TwoPower (d : ℕ) : Prop := ∃ k : ℕ, d = 2^k

private theorem abs_pow {d k : ℕ} (h : d ∣ 2^k) : TwoPower d := by
  induction k generalizing d with
  | zero =>
    rw [Nat.pow_zero] at h
    exact ⟨0, Nat.eq_one_of_dvd_one h⟩
  | succ k ih =>
    rw [Nat.pow_succ'] at h
    by_cases he : d % 2 = 0
    · obtain ⟨u, rfl⟩ : ∃ u, d = 2*u := ⟨d/2, by omega⟩
      obtain ⟨j, hj⟩ := ih ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h)
      exact ⟨j+1, by rw [Nat.pow_succ', hj]⟩
    · obtain ⟨u, hu⟩ := h
      have hm := congrArg (fun x : ℕ => x%2) hu
      change 2 * 2^k % 2 = d*u % 2 at hm
      rw [Nat.mul_mod d u, show d%2 = 1 by omega] at hm
      obtain ⟨v, hv⟩ : ∃ v, u = 2*v := ⟨u/2, by omega⟩
      rw [hv, Nat.mul_left_comm d] at hu
      exact ih ⟨v, by omega⟩

private structure State (d : ℕ) (b : ℕ → ℕ) (n : ℕ) : Prop where
  pos : 0 < b n
  fresh : ¬Seen b n (b n)
  back : ∀ r, b n = d * r → Seen b n (2 * r)

private theorem half_by_next (h : Rule d b) (i t : ℕ) (hi : b i = 2*t) :
    Seen b (i+2) t := by
  by_cases hu : Seen b (i+1) t
  · exact hu.extend (by omega)
  · exact ⟨i+1, by omega, h.half i t hi hu⟩

/-- The key invariant holds for any multiplier greater than two. -/
private theorem state (hd : 2 < d) (h : Rule d b) (n : ℕ) : State d b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have he := h.start
      constructor
      · omega
      · rintro ⟨i, hi, _⟩
        omega
      · intro r hr
        cases r with
        | zero => rw [Nat.mul_zero] at hr; omega
        | succ r => rw [Nat.mul_succ] at hr; omega
    | succ n =>
      have old := ih n (by omega)
      have hp := old.pos
      by_cases ho : b n % 2 = 1
      · obtain ⟨⟨hp', _, hf⟩, hmin⟩ := h.odd n ho
        refine ⟨hp', hf, ?_⟩
        intro r hr
        have hpos : 0 < r := by
          by_contra hn
          rw [show r = 0 by omega, Nat.mul_zero] at hr
          omega
        have hlt : 2*r < d*r := Nat.mul_lt_mul_of_pos_right hd hpos
        by_contra hn
        have hle := hmin (2*r) ⟨by omega, by omega, hn⟩
        omega
      obtain ⟨t, ht⟩ : ∃ t, b n = 2*t := ⟨b n / 2, by omega⟩
      by_cases hu : Seen b (n+1) t
      · have hv := h.triple n t ht hu
        constructor
        · rw [hv]
          exact Nat.mul_pos (by omega) (by omega)
        · rintro ⟨i, hi, he⟩
          have back := (ih i hi).back t (he.trans hv)
          rw [← ht] at back
          exact old.fresh (back.extend (by omega))
        · intro r hr
          have eq := Nat.eq_of_mul_eq_mul_left (show 0 < d by omega) (hv.symm.trans hr)
          exact ⟨n, by omega, by omega⟩
      · have hv := h.half n t ht hu
        constructor
        · omega
        · rw [hv]
          exact hu
        · intro r hr
          have prev : b n = d * (2*r) := by
            rw [ht, ← hv, hr, Nat.mul_left_comm 2]
          obtain ⟨i, hi, he⟩ := old.back (2*r) prev
          exact (half_by_next h i (2*r) he).extend (by omega)

theorem injective (hd : 2 < d) (h : Rule d b) : Function.Injective b := by
  intro i j he
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((state hd h j).fresh ⟨i, hij, he⟩)
  · exact hij
  · exact False.elim ((state hd h i).fresh ⟨j, hij, he.symm⟩)

private theorem eventually_above (hd : 2 < d) (h : Rule d b) (x : ℕ) :
    ∃ start, ∀ i ≥ start, x < b i := by
  induction x with
  | zero => exact ⟨0, fun i _ => (state hd h i).pos⟩
  | succ x ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases occ : ∃ i, b i = x+1
    · obtain ⟨j, hj⟩ := occ
      refine ⟨s+j+1, ?_⟩
      intro i hi
      have hi' := hs i (by omega)
      have hne : b i ≠ b j := fun eq => (show i ≠ j by omega) (injective hd h eq)
      omega
    · refine ⟨s, ?_⟩
      intro i hi
      have hi' := hs i hi
      have hne : b i ≠ x+1 := fun eq => occ ⟨i, eq⟩
      omega

/-- Along a tail made exclusively of even values each step multiplies by
either 1/2 or d/2. -/
private theorem tail_identity (h : Rule d b) (s : ℕ) (hs : ∀ i ≥ s, b i % 2 ≠ 1)
    (p : ℕ) (hp : s ≤ p) (k : ℕ) : ∃ e : ℕ, 2^k * b (p+k) = d^e * b p := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    have ne := hs (p+k) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, b (p+k) = 2*t := ⟨b (p+k)/2, by omega⟩
    rw [ht] at he
    rw [Nat.pow_succ 2, show p+k.succ = p+k+1 by omega, Nat.mul_assoc]
    by_cases hu : Seen b (p+k+1) t
    · refine ⟨e+1, ?_⟩
      rw [h.triple _ _ ht hu, Nat.mul_left_comm 2 d, Nat.mul_left_comm (2^k) d,
        he, Nat.pow_succ', Nat.mul_assoc]
    · exact ⟨e, by rwa [h.half _ _ ht hu]⟩

private theorem later_odd (hd : 2 < d) (hnp : ¬TwoPower d) (h : Rule d b)
    (s : ℕ) : ∃ i ≥ s, b i % 2 = 1 := by
  by_contra hn
  have hs : ∀ i ≥ s, b i % 2 ≠ 1 := fun i hi e => hn ⟨i, hi, e⟩
  let B := Finset.univ.sup (fun i : Fin s => b i.val)
  obtain ⟨N, hN⟩ := eventually_above hd h (2*B)
  have decrease : ∀ i ≥ s+N, b (i+1) ≤ b i := by
    intro i hi
    have ne := hs i (by omega)
    obtain ⟨t, ht⟩ : ∃ t, b i = 2*t := ⟨b i/2, by omega⟩
    by_cases hu : Seen b (i+1) t
    · obtain ⟨p, hp, he⟩ := hu
      have hp' : s ≤ p := by
        by_contra hn'
        let j : Fin s := ⟨p, by omega⟩
        have hle : b p ≤ B :=
          Finset.le_sup (f := fun i : Fin s => b i.val) (Finset.mem_univ j)
        have hgt := hN i (by omega)
        omega
      obtain ⟨e, hh⟩ := tail_identity h s hs p hp' (i-p)
      rw [show p + (i-p) = i by omega, ht, ← he, ← Nat.mul_assoc,
        ← Nat.pow_succ] at hh
      have heq := Nat.eq_of_mul_eq_mul_right (state hd h p).pos hh
      cases e with
      | zero => rw [Nat.pow_zero, Nat.pow_succ'] at heq; omega
      | succ e =>
        exact False.elim (hnp (abs_pow (d := d) (k := i-p+1)
          ⟨d^e, by rw [heq, Nat.pow_succ']⟩))
    · have hhalf := h.half i t ht hu
      omega
  have bound : ∀ k, b (s+N+k) ≤ b (s+N) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.le_trans (decrease (s+N+k) (by omega)) ih
  obtain ⟨j, hj⟩ := eventually_above hd h (b (s+N))
  exact Nat.not_lt_of_ge (bound j) (hj (s+N+j) (by omega))

private theorem first_even (h : Rule d b) : b 1 = 2 := by
  obtain ⟨⟨hp, he, _⟩, hmin⟩ := h.odd 0 (by rw [h.start])
  have free : Free b 0 2 := by
    refine ⟨by decide, by decide, ?_⟩
    rintro ⟨i, hi, he⟩
    rw [show i = 0 by omega, h.start] at he
    omega
  have hle : b 1 ≤ 2 := hmin _ free
  change 0 < b 1 at hp
  change b 1 % 2 = 0 at he
  omega

private theorem powers_only (h : Rule d b) (hi : Function.Injective b) (hd : TwoPower d)
    (n : ℕ) : TwoPower (b n) := by
  obtain ⟨v, hv⟩ := hd
  induction n with
  | zero => exact ⟨0, h.start⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    cases k with
    | zero =>
      have hn : n = 0 := hi (hk.trans h.start.symm)
      rw [hn]
      exact ⟨1, first_even h⟩
    | succ k =>
      rw [Nat.pow_succ'] at hk
      by_cases hu : Seen b (n+1) (2^k)
      · exact ⟨v+k, by rw [h.triple _ _ hk hu, hv, Nat.pow_add]⟩
      · exact ⟨k, h.half _ _ hk hu⟩

/-- Full classification of the parameterized rule. -/
theorem classification (hd : 0 < d) (h : Rule d b) :
    Set.BijOn b Set.univ {x | 0 < x} ↔ ¬TwoPower d := by
  constructor
  · intro hb hp
    have hi : Function.Injective b :=
      fun i j he => hb.2.1 (Set.mem_univ i) (Set.mem_univ j) he
    obtain ⟨i, _, he⟩ := hb.2.2 (show 3 ∈ {x : ℕ | 0 < x} from by decide)
    obtain ⟨k, hk⟩ := powers_only h hi hp i
    rw [he] at hk
    cases k with
    | zero => rw [Nat.pow_zero] at hk; omega
    | succ k => rw [Nat.pow_succ'] at hk; omega
  · intro hnp
    have hd' : 2 < d := by
      by_contra hn
      rcases (show d = 1 ∨ d = 2 by omega) with he | he
      · exact hnp ⟨0, he⟩
      · exact hnp ⟨1, he⟩
    refine ⟨fun i _ => (state hd' h i).pos, (injective hd' h).injOn, ?_⟩
    intro x hx
    change 0 < x at hx
    obtain ⟨s, hs⟩ := eventually_above hd' h (2*x)
    obtain ⟨j, hj, ho⟩ := later_odd hd' hnp h s
    have big := hs (j+1) (by omega)
    have visited : Seen b (j+1) (2*x) := by
      by_contra hn
      have hle := (h.odd j ho).2 (2*x) ⟨by omega, by omega, hn⟩
      omega
    obtain ⟨i, _, he⟩ := visited
    obtain ⟨p, _, hp⟩ := half_by_next h i x he
    exact ⟨p, Set.mem_univ _, hp⟩

theorem main (d : ℕ) (hd : 0 < d) :
    Set.BijOn (a d) Set.univ {x | 0 < x} ↔ ¬∃ k : ℕ, d = 2^k :=
  classification hd (a_rule d)

/-- The original multiplier in A382822. -/
theorem original : Set.BijOn (a 3) Set.univ {x | 0 < x} := by
  apply (main 3 (by decide)).mpr
  rintro ⟨k, hk⟩
  cases k with
  | zero => rw [Nat.pow_zero] at hk; omega
  | succ k => rw [Nat.pow_succ'] at hk; omega

#print axioms a_rule
#print axioms classification
#print axioms main
#print axioms original
end A382822Family
