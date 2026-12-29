import A372983Sharp

/-!
The exact beginning of the common tails. Two admissible solutions
with the same label agree from 551 on. The index cannot be lowered.
-/

namespace A372983.Family

def signature : Fin 8 → State
  | 0 => ⟨23,23,23,0⟩
  | 1 => ⟨23,24,24,0⟩
  | 2 => ⟨24,26,26,0⟩
  | 3 => ⟨24,23,25,0⟩
  | 4 => ⟨25,26,25,0⟩
  | 5 => ⟨24,25,24,0⟩
  | 6 => ⟨23,26,25,0⟩
  | _ => ⟨25,23,24,0⟩

def signatureTest (k : ℕ) : Bool :=
  let s := advance 230 324 (unpack k)
  decide (∃ i : Fin 8, s.x=(signature i).x ∧ s.y=(signature i).y ∧
    s.z=(signature i).z ∧ (signature i).peak ≤ s.peak)

theorem signatureTest_all : B324.all signatureTest = true := by decide +kernel

theorem signatureEnd : ∀ i : Fin 8,
    let s := advance 22 554 (signature i)
    s.x=(phase i).x ∧ s.y=(phase i).y ∧ s.z=(phase i).z ∧
      (phase i).peak ≤ s.peak := by decide +kernel

theorem signature_valid {f : ℕ → ℕ} (hr : Rec f) (hi : Starts f) {i : Fin 8}
    (h : Here f 0 i) : Attached f 554 (signature i) := by
  obtain ⟨hb,_⟩ := audit_list_ok hr (by decide) (member17 hr hi) audit100
  obtain ⟨hc,_⟩ := audit_list_ok hr (by decide) hb audit196
  obtain ⟨⟨k,hk,hx⟩,_⟩ := audit_list_ok hr (by decide) hc audit324
  have ht := List.all_eq_true.mp signatureTest_all k hk
  simp only [signatureTest,decide_eq_true_eq] at ht
  obtain ⟨j,hj⟩ := ht
  have ha : Attached f 554 (signature j) :=
    (advance_attached hr (by decide) hx 230).weaken hj
  have he : Here f 0 j :=
    (advance_attached hr (by decide) ha 22).weaken (signatureEnd j)
  rwa [phase_unique h he]

theorem same_from_551 {f g : ℕ → ℕ} (hf : Rec f) (hg : Rec g) (sf : Starts f)
    (sg : Starts g) {i : Fin 8} (hi : Here f 0 i) (hj : Here g 0 i)
    (n : ℕ) (hn : 551 ≤ n) : f n = g n := by
  have a0 := signature_valid hf sf hi
  have b0 := signature_valid hg sg hj
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 554 ≤ n
    · rw [hf n (by omega),hg n (by omega),ih (n-1) (by omega) (by omega),
        ih (n-2) (by omega) (by omega),ih (n-3) (by omega) (by omega)]
    rcases (show n = 551 ∨ n = 552 ∨ n=553 by omega) with rfl | rfl | rfl
    · exact a0.1.trans b0.1.symm
    · exact a0.2.1.trans b0.2.1.symm
    · exact a0.2.2.1.trans b0.2.2.1.symm

theorem collapse {f g : ℕ → ℕ} (hf : Rec f) (hg : Rec g) (sf : Starts f) (sg : Starts g)
    (h : ∃ b : ℕ, ∀ n : ℕ, b ≤ n → f n = g n) : ∀ n : ℕ, 551 ≤ n → f n = g n := by
  obtain ⟨i,hi⟩ := entry hf sf
  obtain ⟨j,hj⟩ := entry hg sg
  have hi' : Here f 0 i := hi
  have hj' : Here g 0 j := hj
  obtain rfl := (eventual_iff hf hg hi' hj').mp h
  exact same_from_551 hf hg sf sg hi' hj'

set_option maxRecDepth 5000 in
theorem last_pair :
    ∃ f g : ℕ → ℕ, Rec f ∧ Rec g ∧ Starts f ∧ Starts g ∧
      f 1 ≤ f 2 ∧ f 2 ≤ f 3 ∧ g 1 ≤ g 2 ∧ g 2 ≤ g 3 ∧
      f 550 ≠ g 550 ∧ ∀ n, 551 ≤ n → f n = g n := by
  let s : State := ⟨5,6,11,0⟩
  obtain ⟨hf,sf,hf1,hf2,hh⟩ := witness_valid 0
  have sg : Starts (build s) := by
    change 1 ≤ (5:ℕ) ∧ 1 ≤ (6:ℕ) ∧ 1 ≤ (11:ℕ) ∧ min 5 11 ≤ (6:ℕ) ∧ 6 ≤ 5*(11:ℕ)
    decide
  have hg : Here (build s) 0 0 := by
    have hc : Attached (build s) 4 s := build_initial s (by unfold s; decide)
    have he : Attached (build s) 576 (phase 0) := by
      refine (advance_attached (build_rec s) (by decide) hc 572).weaken ?_
      unfold s
      decide +kernel
    exact he
  refine ⟨_,_,hf,build_rec s,sf,sg,hf1,hf2,show (5:ℕ) ≤ 6 by decide,
    show (6:ℕ) ≤ 11 by decide,?_,same_from_551 hf (build_rec s) sf sg hh hg⟩
  rw [show 550=4+546 by decide,build_eval (witness 0) (by decide),build_eval s (by unfold s; decide)]
  unfold s
  decide +kernel




end A372983.Family
