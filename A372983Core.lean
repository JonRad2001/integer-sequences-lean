import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
OEIS A372983, https://oeis.org/A372983, revision 16.
The two questions are in the comment by Charles R. Greathouse IV
dated 16 July 2024. The recurrence and indexing are reproduced below.
-/

namespace A372983

/-- The three preceding values and the largest value seen so far. -/
structure State where
  x : ℕ
  y : ℕ
  z : ℕ
  peak : ℕ
  deriving DecidableEq, Repr

def initial : State := ⟨1,2,4,4⟩

def State.feed (s : State) (w : ℕ) : State :=
  ⟨s.y,s.z,w,max s.peak w⟩

def value (n : ℕ) (s : State) : ℕ := (s.y+s.z+n)/(s.x+1)

/-- The state just before deciding the term at index n, for n >= 4. -/
def before : ℕ → State
  | 0 => initial
  | n+1 =>
    if n < 4 then initial else
    let s := before n
    s.feed (value n s)

/-- One-based sequence. The value a 0 is an unused auxiliary value. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n+3 => (before (n+4)).z

theorem starts : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 := by decide

theorem step {n : ℕ} (h : 4 ≤ n) :
    before (n+1) = (before n).feed (value n (before n)) := by
  rw [before, if_neg (by omega)]

theorem readout {n : ℕ} (h : 3 ≤ n) : a n = (before (n+1)).z := by
  obtain ⟨k, rfl⟩ : ∃ k, n=k+3 := ⟨n-3, by omega⟩
  rfl

theorem eval {n : ℕ} (h : 4 ≤ n) : a n = value n (before n) := by
  rw [readout (by omega), step h]
  rfl

theorem window (n : ℕ) (h : 4 ≤ n) :
    (before n).x = a (n-3) ∧ (before n).y = a (n-2) ∧ (before n).z = a (n-1) := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [step hn]
    simp only [State.feed]
    rw [show n+1-3=n-2 by omega, show n+1-2=n-1 by omega, show n+1-1=n by omega,
      eval hn]
    exact ⟨ih.2.1, ih.2.2, rfl⟩

/-- This is exactly the defining formula for every index from four on. -/
theorem recurrence (n : ℕ) (h : 4 ≤ n) :
    a n = (a (n-1) + a (n-2) + n) / (a (n-3)+1) := by
  obtain ⟨hx,hy,hz⟩ := window n h
  rw [eval h, value, hx, hy, hz, Nat.add_comm (a (n-2))]

theorem unique {b : ℕ → ℕ} (h1 : b 1 = 1) (h2 : b 2 = 2) (h3 : b 3 = 4)
    (hr : ∀ n : ℕ, 4 ≤ n → b n = (b (n-1) + b (n-2) + n) / (b (n-3)+1))
    (n : ℕ) (hn : 1 ≤ n) : b n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 4 ≤ n
    · rw [hr n h, recurrence n h, ih (n-1) (by omega) (by omega),
        ih (n-2) (by omega) (by omega), ih (n-3) (by omega) (by omega)]
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
    · exact h1.trans starts.1.symm
    · exact h2.trans starts.2.1.symm
    · exact h3.trans starts.2.2.symm

theorem peak_exact (n : ℕ) (h : 4 ≤ n) :
    (∃ i : ℕ, 1 ≤ i ∧ i < n ∧ a i = (before n).peak) ∧
    ∀ i : ℕ, 1 ≤ i → i < n → a i ≤ (before n).peak := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨⟨3, by decide, by decide, by decide⟩, ?_⟩
    intro i hi hu
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  | succ n hn ih =>
    rw [step hn, ← eval hn]
    simp only [State.feed]
    obtain ⟨⟨k,hk,hkn,hv⟩, hall⟩ := ih
    constructor
    · by_cases hm : (before n).peak ≤ a n
      · exact ⟨n, by omega, by omega, by omega⟩
      · exact ⟨k, hk, by omega, by omega⟩
    · intro i hi hu
      by_cases he : i = n
      · rw [he]; omega
      have := hall i hi (by omega)
      omega

/-- Desired property at a single step in the row beginning at m^2. -/
def Good (m n : ℕ) : Prop :=
  m ≤ a n + 2 ∧ a n ≤ m+4 ∧ a n ≤ (before n).peak + 1

/-- A segment certificate may be used whenever its initial state occurs. -/
def Run (m n len : ℕ) (s e : State) : Prop :=
  before n = s →
    before (n+len) = e ∧ ∀ i, n ≤ i → i < n+len → Good m i

theorem Run.join {m n l r : ℕ} {s t e : State}
    (h : Run m n l s t) (k : Run m (n+l) r t e) : Run m n (l+r) s e := by
  intro hi
  obtain ⟨hh, ha⟩ := h hi
  obtain ⟨he, hb⟩ := k hh
  rw [← Nat.add_assoc]
  refine ⟨he, ?_⟩
  intro i h1 h2
  by_cases hu : i < n+l
  · exact ha i h1 hu
  · exact hb i (by omega) h2

def State.shift (s : State) (d : ℕ) : State :=
  ⟨s.x+d,s.y+d,s.z+d,s.peak+d⟩

theorem State.shift_zero (s : State) : s.shift 0 = s := by cases s; rfl

theorem State.shift_twice (s : State) (d h : ℕ) :
    (s.shift d).shift h = s.shift (d+h) := by
  simp [State.shift, Nat.add_assoc]

theorem State.shift_feed (s : State) (w d : ℕ) :
    (s.shift d).feed (w+d) = (s.feed w).shift d := by
  simp only [State.shift, State.feed]
  congr 1
  omega

/-- A finite certificate checks the initial and final states, both
bounds on the new value and the record increase. For rows to be
translated it also checks a slope interval [p,q]. Marker p=3 is used
only in the finite initial part where d=0. -/
def check (m p q : ℕ) (e : State) : ℕ → ℕ → State → Bool
  | 0, _, s => decide (s = e)
  | l+1, t, s =>
    let w := value (m^2+t) s
    decide (m ≤ w+2 ∧ w ≤ m+4 ∧ w ≤ s.peak+1 ∧
      (p = 3 ∨ w+s.x ≤ 2*m+1+p ∧ 2*m+1+q ≤ w+s.x+1)) &&
    check m p q e l (t+1) (s.feed w)

/-- The floor is preserved after shifting each value by d, the square
root of the row by d, and the within-row index by h. -/
theorem translated_value (m t d h p q : ℕ) (s : State)
    (hp : p ≠ 3 ∨ d = 0) (hl : p*d ≤ h) (hu : h ≤ q*d)
    (hb : p = 3 ∨ value (m^2+t) s+s.x ≤ 2*m+1+p ∧
      2*m+1+q ≤ value (m^2+t) s+s.x+1) :
    value ((m+d)^2+(t+h)) (s.shift d) = value (m^2+t) s + d := by
  let w := value (m^2+t) s
  have hc : (w+s.x)*d ≤ (2*m+1)*d+h ∧ (2*m+1)*d+h ≤ (w+s.x+1)*d := by
    by_cases hz : d = 0
    · subst d
      simp only [Nat.mul_zero] at hu ⊢
      omega
    obtain ⟨ha,hb⟩ := hb.resolve_left (hp.resolve_right hz)
    change w + s.x ≤ _ at ha
    change _ ≤ w + s.x + 1 at hb
    constructor
    · have h' := Nat.mul_le_mul_right d ha
      nlinarith
    · have h' := Nat.mul_le_mul_right d hb
      nlinarith
  have hlo : w * (s.x+1) ≤ s.y+s.z+(m^2+t) := Nat.div_mul_le_self _ _
  have hhi : s.y+s.z+(m^2+t) < (s.x+1)*(w+1) :=
    Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  change (s.y+d+(s.z+d)+((m+d)^2+(t+h))) / (s.x+d+1) = w+d
  apply Nat.div_eq_of_lt_le
  · nlinarith [hc.1]
  · nlinarith [hc.2]

theorem lift_check {m t l p q d h : ℕ} {s e : State}
    (hm : 2 ≤ m) (hp : p ≠ 3 ∨ d = 0) (hl : p*d ≤ h) (hu : h ≤ q*d)
    (hc : check m p q e l t s = true) :
    Run (m+d) ((m+d)^2+(t+h)) l (s.shift d) (e.shift d) := by
  induction l generalizing t s with
  | zero =>
    simp only [check, decide_eq_true_eq] at hc
    subst s
    exact fun hi => ⟨hi, by intro i h1 h2; omega⟩
  | succ l ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ha,hb,hr,hs⟩,ht⟩ := hc
    let w := value (m^2+t) s
    let n := (m+d)^2+(t+h)
    have hn : 4 ≤ n := by unfold n; nlinarith
    have hw : value n (s.shift d) = w+d := translated_value _ _ _ _ _ _ _ hp hl hu hs
    have single : Run (m+d) n 1 (s.shift d) ((s.feed w).shift d) := by
      intro hi
      constructor
      · rw [step hn, hi, hw, State.shift_feed]
      · intro i h1 h2
        rw [show i=n by omega, Good, eval hn, hi, hw]
        change m+d ≤ w+d+2 ∧ w+d ≤ m+d+4 ∧ w+d ≤ s.peak+d+1
        unfold w
        omega
    have tail : Run (m+d) (n+1) l ((s.feed w).shift d) (e.shift d) := by
      rw [show n+1 = (m+d)^2+(t+1+h) by unfold n; omega]
      exact ih ht
    rw [show l+1=1+l by omega]
    exact single.join tail

/-- A six-step block that returns to the same state can be repeated.
Its offset ranges between p*d and (p+1)*d. -/
theorem repeat_six {m t p d : ℕ} {s : State} (hm : 2 ≤ m) (hp : p ≠ 3)
    (hd : 6 ∣ d) (hc : check m p (p+1) s 6 t s = true) :
    Run (m+d) ((m+d)^2+(t+p*d)) (6+d) (s.shift d) (s.shift d) := by
  have repeat_block : ∀ r : ℕ, 6*r ≤ d →
      Run (m+d) ((m+d)^2+(t+p*d)) (6+6*r) (s.shift d) (s.shift d) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h := lift_check (d:=d) (h:=p*d) hm (Or.inl hp) le_rfl (by nlinarith) hc
      simpa using h
    | succ r ih =>
      intro hr
      have head := ih (by omega)
      have tail := lift_check (d:=d) (h:=p*d+6*(r+1)) hm (Or.inl hp) (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) hc
      rw [show (m+d)^2+(t+(p*d+6*(r+1))) =
        (m+d)^2+(t+p*d)+(6+6*r) by omega] at tail
      rw [show 6+6*(r+1) = 6+6*r+6 by omega]
      exact head.join tail
  obtain ⟨r, hr⟩ := hd
  have h := repeat_block r (by omega)
  rwa [← hr] at h

#print axioms recurrence
#print axioms unique
#print axioms lift_check
#print axioms repeat_six

end A372983
