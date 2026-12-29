import A372983Orbit

/-!
All eight trajectories occur for positive nondecreasing triples.
Two such labels agree exactly when their eventual tails agree.
-/

namespace A372983.Family

def build (s : State) : ℕ → ℕ
  | 0 => 0
  | 1 => s.x
  | 2 => s.y
  | 3 => s.z
  | n+4 => (build s (n+3)+build s (n+2)+(n+4))/(build s (n+1)+1)

theorem build_rec (s : State) : Rec (build s) := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+4 := ⟨n-4,by omega⟩
  rw [build]
  rfl

def witness : Fin 8 → State
  | 0 => ⟨1,1,1,0⟩
  | 1 => ⟨1,1,5,0⟩
  | 2 => ⟨1,1,2,0⟩
  | 3 => ⟨1,1,11,0⟩
  | 4 => ⟨1,5,5,0⟩
  | 5 => ⟨1,7,8,0⟩
  | 6 => ⟨1,2,8,0⟩
  | _ => ⟨4,4,5,0⟩

theorem witness_mono : ∀ i : Fin 8,
    let s := witness i
    1 ≤ s.x ∧ 1 ≤ s.y ∧ 1 ≤ s.z ∧ s.x ≤ s.y ∧ s.y ≤ s.z ∧
    min s.x s.z ≤ s.y ∧ s.y ≤ s.x*s.z ∧ s.peak=0 := by decide +kernel

set_option maxRecDepth 5000 in
theorem witness_run : ∀ i : Fin 8,
    let s := advance 572 4 (witness i)
    let e := phase i
    s.x=e.x ∧ s.y=e.y ∧ s.z=e.z ∧ e.peak ≤ s.peak := by decide +kernel

theorem witness_valid (i : Fin 8) :
    let f := build (witness i)
    Rec f ∧ Starts f ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3 ∧ Here f 0 i := by
  let s := witness i
  obtain ⟨hx,hy,hz,hxy,hyz,hl,hu,hp⟩ := witness_mono i
  have ha : Attached (build s) 4 s :=
    ⟨rfl,rfl,rfl,1,by decide,by decide,hp.le.trans (Nat.zero_le _)⟩
  have he : Attached (build s) 576 (phase i) :=
    (advance_attached (build_rec s) (by decide) ha 572).weaken (witness_run i)
  exact ⟨build_rec s,⟨hx,hy,hz,hl,hu⟩,hxy,hyz,he⟩

theorem all_eight (i : Fin 8) :
    ∃ f : ℕ → ℕ, Rec f ∧ Starts f ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3 ∧ Here f 0 i :=
  ⟨build (witness i),witness_valid i⟩

set_option maxRecDepth 5000 in
theorem original_run :
    let s := advance 572 4 initial
    let e := phase 1
    s.x=e.x ∧ s.y=e.y ∧ s.z=e.z ∧ e.peak ≤ s.peak := by decide +kernel

theorem original_rec : Rec a := recurrence

theorem original_phase : Here a 0 1 := by
  have ha : Attached a 4 initial :=
    ⟨rfl,rfl,rfl,3,by decide,by decide,le_rfl⟩
  exact (advance_attached original_rec (by decide) ha 572).weaken original_run




theorem common_tail {f g : ℕ → ℕ} (hf : Rec f) (hg : Rec g) {i : Fin 8}
    (hi : Here f 0 i) (hj : Here g 0 i) (n : ℕ) (hn : 573 ≤ n) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 576 ≤ n
    · rw [hf n (by omega),hg n (by omega),ih (n-1) (by omega) (by omega),
        ih (n-2) (by omega) (by omega),ih (n-3) (by omega) (by omega)]
    rcases (show n = 573 ∨ n = 574 ∨ n=575 by omega) with rfl | rfl | rfl
    · exact hi.1.trans hj.1.symm
    · exact hi.2.1.trans hj.2.1.symm
    · exact hi.2.2.1.trans hj.2.2.1.symm

theorem eventual_iff {f g : ℕ → ℕ} (hf : Rec f) (hg : Rec g) {i j : Fin 8}
    (hi : Here f 0 i) (hj : Here g 0 j) :
    (∃ b : ℕ, ∀ n : ℕ, b ≤ n → f n = g n) ↔ i=j := by
  constructor
  · rintro ⟨b,hb⟩
    have hu : b+3 ≤ cut (4*b) := by
      unfold cut
      nlinarith [Nat.zero_le (b^2)]
    have ha := orbit_all hf hi (4*b)
    have hc := orbit_all hg hj (4*b)
    rw [orbit_full] at ha hc
    obtain ⟨hx,hy,hz,_⟩ := ha
    obtain ⟨hx',hy',hz',_⟩ := hc
    rw [hb _ (by omega)] at hx
    rw [hb _ (by omega)] at hy
    rw [hb _ (by omega)] at hz
    simp only [State.shift] at hx hy hz hx' hy' hz'
    exact phase_distinct i j (by omega) (by omega) (by omega)
  · rintro rfl
    exact ⟨573,common_tail hf hg hi hj⟩



end A372983.Family
