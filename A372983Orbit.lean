import A372983Starts
import A372983Tiles

namespace A372983.Family

def Span (f : ℕ → ℕ) (u v : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ n, u ≤ n → n < v → Safe f n) ∧
  ∀ k, tally f k v = tally f k u + g k

theorem Span.join {f : ℕ → ℕ} {u v w : ℕ} {g h : ℕ → ℕ}
    (a : Span f u v g) (b : Span f v w h) :
    Span f u w (fun k => g k + h k) := by
  constructor
  · intro n hn he
    by_cases hc : n < v
    · exact a.1 n hn hc
    · exact b.1 n (by omega) he
  · intro k
    rw [b.2, a.2, Nat.add_assoc]

def partSum (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => partSum g n + g n

def sixCount (i : Fin 8) (k : ℕ) : ℕ :=
  partSum (fun r => rowCount i r k) 6

def sixGain (i : Fin 8) (k : ℕ) : ℕ :=
  partSum (fun r => rowGain i r k) 6

def cut (j : ℕ) : ℕ := (24+6*j)^2
def Here (f : ℕ → ℕ) (j : ℕ) (i : Fin 8) : Prop :=
  Attached f (cut j) ((phase i).shift (6*j))

theorem step_rows {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} {j : ℕ}
    (hi : Here f j i) (r : ℕ) (hu : r ≤ 6) :
    Attached f ((24+r+6*j)^2) ((tile i r).start.shift (6*j)) ∧
    Span f (cut j) ((24+r+6*j)^2) (fun k =>
      partSum (fun a => rowCount i a k) r + j * partSum (fun a => rowGain i a k) r) := by
  induction r with
  | zero =>
    rw [tile_start]
    refine ⟨hi,?_,?_⟩
    · intro n hn he
      exact False.elim (Nat.not_lt.mpr hn he)
    · intro k
      simp only [partSum, Nat.mul_zero, Nat.add_zero, cut]
  | succ r ih =>
    obtain ⟨h0,h1⟩ := ih (by omega)
    obtain ⟨h2,h3,h4⟩ := full_row i r (by omega) j f hr h0
    have hu' : (24+r+6*j)^2+(2*(24+r+6*j)+1) = (24+(r+1)+6*j)^2 := by ring
    rw [hu'] at h2 h3 h4
    have tail : Span f ((24+r+6*j)^2) ((24+(r+1)+6*j)^2)
        (fun k => rowCount i r k + j * rowGain i r k) := ⟨h3,h4⟩
    have both := h1.join tail
    refine ⟨h2,both.1,fun k => ?_⟩
    rw [both.2]
    simp only [partSum]
    ring

theorem six_rows {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} {j : ℕ}
    (hi : Here f j i) :
    Here f (j+1) (turn i) ∧
    Span f (cut j) (cut (j+1)) (fun k => sixCount i k + j*sixGain i k) := by
  obtain ⟨h0,h1⟩ := step_rows hr hi 6 le_rfl
  rw [show (24+6+6*j)^2 = cut (j+1) by unfold cut; ring] at h0 h1
  refine ⟨h0.weaken ?_, h1⟩
  have he := tile_end i
  simp only [State.shift] at he ⊢
  omega

def orbit (i : Fin 8) : ℕ → Fin 8
  | 0 => i
  | j+1 => turn (orbit i j)

theorem orbit_period (i : Fin 8) (j : ℕ) : orbit i (j+4) = orbit i j := by
  change turn (turn (turn (turn (orbit i j)))) = _
  exact four_turns _

theorem orbit_full (i : Fin 8) (u : ℕ) : orbit i (4*u) = i := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [show 4*(u+1)=4*u+4 by omega,orbit_period,ih]

theorem orbit_all {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8}
    (hi : Here f 0 i) (j : ℕ) : Here f j (orbit i j) := by
  induction j with
  | zero => exact hi
  | succ j ih => exact (six_rows hr ih).1

theorem phase_exists {f : ℕ → ℕ} (hr : Rec f) (hi : Starts f) :
    ∃ i : Fin 8, ∀ j : ℕ, Here f j (orbit i j) := by
  obtain ⟨i,h⟩ := entry hr hi
  exact ⟨i,orbit_all hr (show Here f 0 i from h)⟩

theorem phase_distinct : ∀ i j : Fin 8,
    (phase i).x = (phase j).x → (phase i).y = (phase j).y →
    (phase i).z = (phase j).z → i=j := by decide +kernel

theorem phase_unique {f : ℕ → ℕ} {u : ℕ} {i j : Fin 8}
    (hi : Here f u i) (hj : Here f u j) : i = j := by
  obtain ⟨hx,hy,hz,_⟩ := hi
  obtain ⟨hx',hy',hz',_⟩ := hj
  simp only [State.shift] at hx hy hz hx' hy' hz'
  exact phase_distinct i j (by omega) (by omega) (by omega)

/-- There is exactly one labelled trajectory. -/
theorem classified {f : ℕ → ℕ} (hr : Rec f) (hi : Starts f) :
    ∃! i : Fin 8, ∀ j : ℕ, Here f j (orbit i j) := by
  obtain ⟨i,h⟩ := phase_exists hr hi
  exact ⟨i,h,fun _ hj => phase_unique (hj 0) (h 0)⟩

theorem safe_from_phase {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8}
    (hi : Here f 0 i) {n : ℕ} (hn : 576 ≤ n) : Safe f n := by
  let j := (n.sqrt-24)/6
  have hs : 24 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hl : cut j ≤ n := Nat.le_sqrt'.mp (by unfold j; omega)
  have hu : n < cut (j+1) := by
    unfold cut
    by_contra! h
    have := Nat.le_sqrt'.mpr h
    unfold j at this
    omega
  exact (six_rows hr (orbit_all hr hi j)).2.1 n hl hu

/-- All starts in the stated class have the same uniform bounds and
no record skip from 576 onward. -/
theorem safe {f : ℕ → ℕ} (hr : Rec f) (hi : Starts f) {n : ℕ}
    (hn : 576 ≤ n) : Safe f n := by
  obtain ⟨i,h⟩ := phase_exists hr hi
  exact safe_from_phase hr (h 0) hn




end A372983.Family
