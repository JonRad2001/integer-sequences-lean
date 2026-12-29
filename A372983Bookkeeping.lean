import A372983Totals

/-! Von den sieben Teilzaehlungen zur gewoehnlichen Anzahl als Finset.card. -/

namespace A372983.Distribution
open A372983 A372983.Family

open Classical in
/-- Stellen 1 ≤ a < n mit f a - sqrt a ≤ t. -/
noncomputable def ganz (f : ℕ → ℕ) (t : ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ganz f t n + if 1 ≤ n ∧ (f n : ℝ) - √(n:ℝ) ≤ t then 1 else 0

open Classical in
theorem ganz_karte (f : ℕ → ℕ) (t : ℝ) (N : ℕ) :
    ganz f t (N+1) = ((Finset.Icc 1 N).filter fun a => (f a : ℝ) - √(a:ℝ) ≤ t).card := by
  induction N with
  | zero => simp [ganz]
  | succ N ih =>
    rw [ganz, ih, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ N+1),
      Finset.filter_insert]
    by_cases h : (f (N+1) : ℝ) - √((N+1 : ℕ):ℝ) ≤ t
    · rw [if_pos ⟨by omega,h⟩, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg (fun h' => h h'.2), if_neg h, Nat.add_zero]

theorem summand (a s : ℕ) : (∑ k ∈ Finset.range 7, if a+2 = s+k then 1 else 0) =
    if s ≤ a+2 ∧ a ≤ s+4 then 1 else 0 := by
  by_cases h : s ≤ a+2
  · have : ∀ k, (a+2 = s+k) ↔ (k = a+2-s) := fun k => by omega
    simp only [this, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> omega
  · rw [Finset.sum_eq_zero (fun k _ => if_neg (by omega)), if_neg (by omega)]

theorem schritt (f : ℕ → ℕ) (t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range 7, teil f t k n ≤ ∑ k ∈ Finset.range 7, teil f t k (n+1) ∧
    ∑ k ∈ Finset.range 7, teil f t k (n+1) + ganz f t n ≤
      ∑ k ∈ Finset.range 7, teil f t k n + ganz f t (n+1) ∧
    (Safe f n → ∑ k ∈ Finset.range 7, teil f t k (n+1) + ganz f t n =
      ∑ k ∈ Finset.range 7, teil f t k n + ganz f t (n+1)) := by
  simp only [teil, ganz, Finset.sum_add_distrib]
  by_cases h : 1 ≤ n ∧ (f n : ℝ) - √(n:ℝ) ≤ t
  · have e : ∀ k, (1 ≤ n ∧ f n + 2 = n.sqrt + k ∧ (f n : ℝ) - √(n:ℝ) ≤ t) ↔
        f n + 2 = n.sqrt + k := fun k => ⟨fun h' => h'.2.1, fun h' => ⟨h.1,h',h.2⟩⟩
    simp only [e, summand, if_pos h]
    refine ⟨by omega, by split_ifs <;> omega, fun hs => ?_⟩
    rw [if_pos ⟨hs.1,hs.2.1⟩]
    omega
  · have e : ∀ k, ¬ (1 ≤ n ∧ f n + 2 = n.sqrt + k ∧ (f n : ℝ) - √(n:ℝ) ≤ t) :=
      fun k h' => h ⟨h'.1,h'.2.2⟩
    simp only [e, if_false, if_neg h, Finset.sum_const_zero]
    exact ⟨by omega, by omega, fun _ => by omega⟩

theorem ganz_le (f : ℕ → ℕ) (t : ℝ) (n : ℕ) : ganz f t (n+1) ≤ n := by
  induction n with
  | zero => simp [ganz]
  | succ n ih => rw [ganz]; split <;> omega

theorem ganz_summe {f : ℕ → ℕ} (t : ℝ) (hs : ∀ n, 576 ≤ n → Safe f n) (n : ℕ) :
    ∑ k ∈ Finset.range 7, teil f t k n ≤ ganz f t n ∧
    ganz f t n ≤ ∑ k ∈ Finset.range 7, teil f t k n + 576 := by
  constructor
  · induction n with
    | zero => simp [teil, ganz]
    | succ n ih => have := (schritt f t n).2.1; omega
  · induction n with
    | zero => simp [ganz]
    | succ n ih =>
      by_cases h : n < 576
      · have := ganz_le f t n; omega
      · have := (schritt f t n).2.2 (hs n (by omega)); omega



end A372983.Distribution
