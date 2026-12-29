import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
OEIS A382822. Source: https://oeis.org/A382822 (revision 35).

An independent formalization. Lean index i corresponds to OEIS index i+1.
The smallest unused even number is required to be positive, as in the
Mathematica program and the table. No assumption of injectivity, positivity
of later terms, or coverage is made in the defining rule.

The theorem permutation proves that every sequence satisfying the rule
is bijective onto the positive integers. The theorem a_rule constructs
such a sequence. The lengths of its even runs are unbounded.
-/

namespace A382822

/-- Seen strictly before index n. -/
def Seen (a : ℕ → ℕ) (n x : ℕ) : Prop := ∃ i < n, a i = x

/-- The current term at n is included among the already used values. -/
def Free (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ ¬Seen a (n + 1) x

structure Rule (a : ℕ → ℕ) : Prop where
  start : a 0 = 1
  odd : ∀ n, a n % 2 = 1 →
    Free a n (a (n + 1)) ∧ ∀ x, Free a n x → a (n + 1) ≤ x
  half : ∀ n t, a n = 2 * t → ¬Seen a (n + 1) t → a (n + 1) = t
  triple : ∀ n t, a n = 2 * t → Seen a (n + 1) t → a (n + 1) = 3 * t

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

private noncomputable def nextTerm {m : ℕ} (v : ℕ) (f : Fin m → ℕ) : ℕ :=
  if v % 2 = 1 then Nat.find (candidate_exists f)
  else if ∃ i, f i = v / 2 then 3 * (v / 2) else v / 2

/-- The actual, recursively defined OEIS sequence with zero-based indices. -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => nextTerm (a n) (fun i : Fin (n + 1) => a i.val)
termination_by n => n
decreasing_by all_goals omega

private theorem finite_seen (n x : ℕ) :
    (∃ i : Fin (n+1), a i.val = x) ↔ Seen a (n+1) x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, hi⟩, he⟩

private theorem finite_free (n x : ℕ) :
    Candidate (fun i : Fin (n+1) => a i.val) x ↔ Free a n x := by
  unfold Candidate Free
  rw [finite_seen]

theorem a_rule : Rule a := by
  constructor
  · rw [a]
  · intro n hn
    have hs : a (n+1) = Nat.find (candidate_exists (fun i : Fin (n+1) => a i.val)) := by
      rw [a, nextTerm, if_pos hn]
    rw [hs]
    exact ⟨(finite_free n _).mp (Nat.find_spec _),
      fun x hx => Nat.find_min' _ ((finite_free n x).mpr hx)⟩
  · intro n t he hn
    have h : a n % 2 ≠ 1 := by omega
    rw [a, nextTerm, if_neg h, show a n / 2 = t by omega, if_neg]
    exact fun hh => hn ((finite_seen n t).mp hh)
  · intro n t he hn
    have h : a n % 2 ≠ 1 := by omega
    rw [a, nextTerm, if_neg h, show a n / 2 = t by omega, if_pos]
    exact (finite_seen n t).mpr hn

end Construction

variable {b : ℕ → ℕ}

private theorem Seen.extend {i j x : ℕ} (h : Seen b i x) (hij : i ≤ j) :
    Seen b j x := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, by omega, he⟩

/-- Two local history properties suffice. Before 4r there was a 2r,
and before 3r there was also a 2r. -/
private structure State (b : ℕ → ℕ) (n : ℕ) : Prop where
  pos : 0 < b n
  fresh : ¬Seen b n (b n)
  four : ∀ r, b n = 4 * r → Seen b n (2 * r)
  three : ∀ r, b n = 3 * r → Seen b n (2 * r)

private theorem state (h : Rule b) (n : ℕ) : State b n := by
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
        omega
      · intro r hr
        omega
    | succ n =>
      have old := ih n (by omega)
      have hp := old.pos
      by_cases ho : b n % 2 = 1
      · obtain ⟨⟨hp', _, hf⟩, hmin⟩ := h.odd n ho
        have lower : ∀ r, 0 < r → 2 * r < b (n+1) → Seen b (n+1) (2*r) := by
          intro r hr hlt
          by_contra hn
          have hle := hmin (2*r) ⟨by omega, by omega, hn⟩
          omega
        exact ⟨hp', hf, fun r hr => lower r (by omega) (by omega),
          fun r hr => lower r (by omega) (by omega)⟩
      obtain ⟨t, ht⟩ : ∃ t, b n = 2*t := ⟨b n / 2, by omega⟩
      by_cases hu : Seen b (n+1) t
      · have hv := h.triple n t ht hu
        constructor
        · omega
        · rintro ⟨i, hi, he⟩
          have back := (ih i hi).three t (he.trans hv)
          rw [← ht] at back
          exact old.fresh (back.extend (by omega))
        · intro r hr
          -- A new value 12s came from 8s. The earlier 4s was followed by 6s.
          obtain ⟨s, hs, hs'⟩ : ∃ s, t = 4*s ∧ r = 3*s :=
            ⟨t / 4, by omega, by omega⟩
          obtain ⟨i, hi, he⟩ := old.four (2*s) (by omega)
          have hh := (ih i (by omega)).four s (by omega)
          have hj := h.triple i (2*s) (by omega) (hh.extend (by omega))
          exact ⟨i+1, by omega, by omega⟩
        · intro r hr
          exact ⟨n, by omega, by omega⟩
      · have hv := h.half n t ht hu
        constructor
        · omega
        · rw [hv]
          exact hu
        · intro r hr
          have hf := old.four (2*r) (by omega)
          rw [show 2 * (2*r) = t by omega] at hf
          exact False.elim (hu (hf.extend (by omega)))
        · intro r hr
          obtain ⟨i, hi, he⟩ := old.three (2*r) (by omega)
          exact ((ih i (by omega)).four r (by omega)).extend (by omega)

theorem injective (h : Rule b) : Function.Injective b := by
  intro i j he
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((state h j).fresh ⟨i, hij, he⟩)
  · exact hij
  · exact False.elim ((state h i).fresh ⟨j, hij, he.symm⟩)

/-- An infinite tail of even terms would require its first term to be
divisible by every power of two. -/
theorem later_odd (h : Rule b) (start : ℕ) : ∃ i ≥ start, b i % 2 = 1 := by
  by_contra hn
  have dv : ∀ k i : ℕ, start ≤ i → 2^k ∣ b i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i hi
      have ne : b i % 2 ≠ 1 := fun he => hn ⟨i, hi, he⟩
      obtain ⟨t, ht⟩ : ∃ t, b i = 2*t := ⟨b i / 2, by omega⟩
      have hh := ih (i+1) (by omega)
      have dd : 2^k ∣ t := by
        by_cases hu : Seen b (i+1) t
        · rw [h.triple i t ht hu] at hh
          exact ((by decide : Nat.Coprime 2 3).pow_left k).dvd_of_dvd_mul_left hh
        · rwa [h.half i t ht hu] at hh
      rw [ht, Nat.pow_succ']
      exact Nat.mul_dvd_mul_left _ dd
  have bad := Nat.le_of_dvd (state h start).pos (dv (b start) start le_rfl)
  exact (Nat.not_le_of_lt Nat.lt_two_pow_self) bad

private theorem eventually_above (h : Rule b) (x : ℕ) :
    ∃ start, ∀ i ≥ start, x < b i := by
  induction x with
  | zero => exact ⟨0, fun i _ => (state h i).pos⟩
  | succ x ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases occ : ∃ i, b i = x+1
    · obtain ⟨j, hj⟩ := occ
      refine ⟨s+j+1, ?_⟩
      intro i hi
      have hi' := hs i (by omega)
      have hne : b i ≠ b j := fun eq => (show i ≠ j by omega) (injective h eq)
      omega
    · refine ⟨s, ?_⟩
      intro i hi
      have hi' := hs i hi
      have hne : b i ≠ x+1 := fun eq => occ ⟨i, eq⟩
      omega

theorem covers (h : Rule b) (x : ℕ) (hx : 0 < x) : ∃ i, b i = x := by
  obtain ⟨s, hs⟩ := eventually_above h (2*x)
  obtain ⟨j, hj, ho⟩ := later_odd h s
  have big := hs (j+1) (by omega)
  have visited : Seen b (j+1) (2*x) := by
    by_contra hn
    have hle := (h.odd j ho).2 (2*x) ⟨by omega, by omega, hn⟩
    omega
  obtain ⟨i, _, he⟩ := visited
  by_cases hu : Seen b (i+1) x
  · obtain ⟨k, _, hk⟩ := hu
    exact ⟨k, hk⟩
  · exact ⟨i+1, h.half i x he hu⟩

/-- The permutation assertion in the OEIS comment. -/
theorem permutation (h : Rule b) : Set.BijOn b Set.univ {x | 0 < x} := by
  refine ⟨fun i _ => (state h i).pos, (injective h).injOn, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := covers h x hx
  exact ⟨i, Set.mem_univ _, hi⟩

theorem main : Set.BijOn a Set.univ {x | 0 < x} := permutation a_rule


/-- The rule determines a unique sequence. -/
theorem unique {c : ℕ → ℕ} (h : Rule b) (g : Rule c) : b = c := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h.start.trans g.start.symm
    | succ n =>
      have he := ih n (by omega)
      have hs (x : ℕ) : Seen b (n+1) x ↔ Seen c (n+1) x := by
        constructor
        · rintro ⟨i, hi, hx⟩
          exact ⟨i, hi, (ih i hi).symm.trans hx⟩
        · rintro ⟨i, hi, hx⟩
          exact ⟨i, hi, (ih i hi).trans hx⟩
      by_cases ho : b n % 2 = 1
      · have hb := h.odd n ho
        have hc := g.odd n (by omega)
        have hf (x : ℕ) : Free b n x ↔ Free c n x := by unfold Free; rw [hs x]
        exact Nat.le_antisymm (hb.2 _ ((hf _).mpr hc.1)) (hc.2 _ ((hf _).mp hb.1))
      obtain ⟨t, ht⟩ : ∃ t, b n = 2*t := ⟨b n / 2, by omega⟩
      by_cases hu : Seen b (n+1) t
      · exact (h.triple n t ht hu).trans (g.triple n t (by omega) ((hs t).mp hu)).symm
      · exact (h.half n t ht hu).trans
          (g.half n t (by omega) (fun u => hu ((hs t).mpr u))).symm

/-- The OEIS indices are 1, 2, ... . The value at zero is outside the domain. -/
noncomputable def oeis (n : ℕ) : ℕ := if n = 0 then 0 else a (n - 1)

theorem one_based_permutation :
    Set.BijOn oeis {n | 1 ≤ n} {x | 1 ≤ x} := by
  constructor
  · intro i hi
    change 1 ≤ i at hi
    change 1 ≤ oeis i
    rw [oeis, if_neg (by omega)]
    exact (state a_rule (i-1)).pos
  constructor
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [oeis, if_neg (by omega), oeis, if_neg (by omega)] at he
    have := injective a_rule he
    omega
  · intro x hx
    obtain ⟨i, hi⟩ := covers a_rule x hx
    refine ⟨i+1, show 1 ≤ i+1 by omega, ?_⟩
    simp [oeis, hi]

/-- Every multiple of four is followed by three halves of itself. -/
theorem after_four (h : Rule b) (i t : ℕ) (ht : b i = 4*t) : b (i+1) = 6*t := by
  have hc := (state h i).four t ht
  have he := h.triple i (2*t) (by omega) (hc.extend (by omega))
  omega

/-- From a value of 2-adic order k, exactly k consecutive even terms remain. -/
theorem even_segment (h : Rule b) (k p q : ℕ) (hq : q % 2 = 1) (hp : b p = 2^k * q) :
    (∀ j < k, b (p+j) % 2 = 0) ∧ b (p+k) % 2 = 1 := by
  induction k generalizing p q with
  | zero =>
    simp [hp, hq]
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hp
    have segment :
        (∀ j < k, b (p+1+j) % 2 = 0) ∧ b (p+1+k) % 2 = 1 := by
      by_cases hu : Seen b (p+1) (2^k * q)
      · have he := h.triple p (2^k * q) hp hu
        apply ih (p+1) (3*q) (by omega)
        rw [he, Nat.mul_left_comm 3]
      · exact ih (p+1) q hq (h.half p _ hp hu)
    constructor
    · intro j hj
      cases j with
      | zero => simp [hp]
      | succ j =>
        rw [show p + j.succ = p+1+j by omega]
        exact segment.1 j (by omega)
    · rw [show p + k.succ = p+1+k by omega]
      exact segment.2

/-- Every positive length occurs as a maximal run of even terms.
It is preceded by an odd number and followed immediately by another. -/
theorem every_run_length (h : Rule b) (L : ℕ) (hL : 0 < L) :
    ∃ i, b i % 2 = 1 ∧ b (i+1) = 2^L ∧
      (∀ j < L, b (i+1+j) % 2 = 0) ∧ b (i+1+L) % 2 = 1 := by
  obtain ⟨p, hp⟩ := covers h (2^L) (Nat.pow_pos (by decide))
  have even : 2^L % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k+1 := ⟨L-1, by omega⟩
    rw [Nat.pow_succ']
    omega
  cases p with
  | zero => rw [h.start] at hp; omega
  | succ i =>
    refine ⟨i, ?_, hp, even_segment h L (i+1) 1 (by decide) (by simpa using hp)⟩
    by_contra hn
    obtain ⟨t, ht⟩ : ∃ t, b i = 2*t := ⟨b i / 2, by omega⟩
    by_cases hu : Seen b (i+1) t
    · have he := h.triple i t ht hu
      have hd : 2^L ∣ 3*t := by rw [← he, hp]
      have ht' := ((by decide : Nat.Coprime 2 3).pow_left L).dvd_of_dvd_mul_left hd
      have hpos := (state h i).pos
      have := Nat.le_of_dvd (show 0 < t by omega) ht'
      omega
    · have he := h.half i t ht hu
      have hf := (state h i).four (t/2) (by omega)
      rw [show 2*(t/2) = t by omega] at hf
      exact hu (hf.extend (by omega))

theorem long_even_runs (h : Rule b) (L : ℕ) :
    ∃ i, ∀ j < L, b (i+j) % 2 = 0 := by
  obtain ⟨i, hi⟩ := covers h (2^L) (Nat.pow_pos (by decide))
  exact ⟨i, (even_segment h L i 1 (by decide) (by simpa using hi)).1⟩

#print axioms a_rule
#print axioms unique
#print axioms main
#print axioms one_based_permutation
#print axioms every_run_length
#print axioms long_even_runs

end A382822
