import A372983Core

/-!
Arbitrary natural-valued solutions of the A372983 recurrence.
A certificate may give a lower bound for the previous maximum.
Each trace also proves an exact histogram for the integer errors.
The bin k corresponds to the error k-2, with no truncated subtraction.
-/

namespace A372983.Family

def Rec (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → f n = (f (n-1)+f (n-2)+n)/(f (n-3)+1)

def Attached (f : ℕ → ℕ) (n : ℕ) (s : State) : Prop :=
  f (n-3) = s.x ∧ f (n-2) = s.y ∧ f (n-1) = s.z ∧
  ∃ k, 1 ≤ k ∧ k < n ∧ s.peak ≤ f k

theorem Attached.out {f : ℕ → ℕ} {n : ℕ} {s : State}
    (hi : Attached f n s) (hr : Rec f) (hn : 4 ≤ n) : f n = value n s := by
  rw [hr n hn, hi.1, hi.2.1, hi.2.2.1, Nat.add_comm s.z]
  rfl

theorem Attached.feed {f : ℕ → ℕ} {n : ℕ} {s : State}
    (hi : Attached f n s) (hr : Rec f) (hn : 4 ≤ n) :
    Attached f (n+1) (s.feed (value n s)) := by
  rw [← hi.out hr hn]
  simp only [Attached, State.feed, show n+1-3=n-2 by omega, show n+1-2=n-1 by omega,
    show n+1-1=n by omega]
  refine ⟨hi.2.1, hi.2.2.1, trivial, ?_⟩
  obtain ⟨k,hk,hkn,hv⟩ := hi.2.2.2
  by_cases h : s.peak ≤ f n
  · exact ⟨n,by omega,by omega,by omega⟩
  · exact ⟨k,hk,by omega,by omega⟩

theorem Attached.weaken {f : ℕ → ℕ} {n : ℕ} {s e : State}
    (hi : Attached f n s)
    (h : s.x=e.x ∧ s.y=e.y ∧ s.z=e.z ∧ e.peak ≤ s.peak) :
    Attached f n e := by
  obtain ⟨k,hk,hkn,hv⟩ := hi.2.2.2
  exact ⟨hi.1.trans h.1,hi.2.1.trans h.2.1,hi.2.2.1.trans h.2.2.1,
    k,hk,hkn,h.2.2.2.trans hv⟩

def Safe (f : ℕ → ℕ) (i : ℕ) : Prop :=
  i.sqrt ≤ f i + 2 ∧ f i ≤ i.sqrt + 4 ∧
  ∃ k, 1 ≤ k ∧ k < i ∧ f i ≤ f k + 1

/-- Count a single bin up to, but excluding, index n. Index zero is ignored. -/
def tally (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f k n + if 1 ≤ n ∧ f n + 2 = n.sqrt + k then 1 else 0

def counts (m : ℕ) : ℕ → ℕ → State → ℕ → ℕ
  | 0, _, _, _ => 0
  | l+1,t,s,k =>
    let w := value (m^2+t) s
    (if w+2 = m+k then 1 else 0) + counts m l (t+1) (s.feed w) k

/-- A trace is universally valid if its incoming window occurs. -/
def Trace (n len : ℕ) (s e : State) (c : ℕ → ℕ) : Prop :=
  ∀ (f : ℕ → ℕ), Rec f → Attached f n s →
    Attached f (n+len) e ∧
    (∀ i, n ≤ i → i < n+len → Safe f i) ∧
    ∀ k, tally f k (n+len) = tally f k n + c k

theorem Trace.join {n l r : ℕ} {s t e : State} {c g : ℕ → ℕ}
    (h : Trace n l s t c) (k : Trace (n+l) r t e g) :
    Trace n (l+r) s e (fun j => c j + g j) := by
  intro f hr hi
  obtain ⟨hh,ha,hc⟩ := h f hr hi
  obtain ⟨he,hb,hg⟩ := k f hr hh
  rw [← Nat.add_assoc]
  refine ⟨he,?_,?_⟩
  · intro i h1 h2
    by_cases hu : i < n+l
    · exact ha i h1 hu
    · exact hb i (by omega) h2
  · intro j
    rw [hg, hc, Nat.add_assoc]

theorem Trace.relabel {n l : ℕ} {s e e' : State} {c g : ℕ → ℕ}
    (h : Trace n l s e c) (he : e.x=e'.x ∧ e.y=e'.y ∧ e.z=e'.z ∧ e'.peak ≤ e.peak)
    (hc : ∀ j, c j = g j) : Trace n l s e' g := by
  intro f hr hi
  obtain ⟨hh,ha,ht⟩ := h f hr hi
  exact ⟨hh.weaken he,ha,fun j => by rw [ht, hc]⟩

theorem lift_trace {m t l p q d h : ℕ} {s e : State}
    (hm : 2 ≤ m) (hp : p ≠ 3 ∨ d = 0) (hl : p*d ≤ h) (hu : h ≤ q*d)
    (hc : check m p q e l t s = true) (hlim : t+h+l ≤ 2*(m+d)+1) :
    Trace ((m+d)^2+(t+h)) l (s.shift d) (e.shift d) (counts m l t s) := by
  induction l generalizing t s with
  | zero =>
    simp only [check, decide_eq_true_eq] at hc
    subst s
    exact fun _ _ hi => ⟨hi,by intro i h1 h2; omega,fun _ => rfl⟩
  | succ l ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ha,hb,hr,hs⟩,ht⟩ := hc
    let w := value (m^2+t) s
    let n := (m+d)^2+(t+h)
    have hn : 4 ≤ n := by unfold n; nlinarith
    have hm' : n.sqrt = m+d := Nat.sqrt_add_eq' _ (by omega)
    have hw : value n (s.shift d) = w+d := translated_value _ _ _ _ _ _ _ hp hl hu hs
    have single : Trace n 1 (s.shift d) ((s.feed w).shift d)
        (fun k => if w+2 = m+k then 1 else 0) := by
      intro f hf hi
      have hw' : f n = w+d := (hi.out hf hn).trans hw
      refine ⟨?_,?_,?_⟩
      · have out := hi.feed hf hn
        rwa [hw, State.shift_feed] at out
      · intro i h1 h2
        rw [show i=n by omega, Safe, hw', hm']
        obtain ⟨k,hk,hkn,hv⟩ := hi.2.2.2
        change s.peak + d ≤ f k at hv
        unfold w
        exact ⟨by omega,by omega,k,hk,hkn,by omega⟩
      · intro k
        rw [tally, hw', hm']
        simp only [show (1 ≤ n ∧ w+d+2=m+d+k) ↔ w+2=m+k by omega]
    have tail : Trace (n+1) l ((s.feed w).shift d) (e.shift d)
        (counts m l (t+1) (s.feed w)) := by
      rw [show n+1 = (m+d)^2+(t+1+h) by unfold n; omega]
      exact ih ht (by omega)
    have both := single.join tail
    rw [show 1+l=l+1 by omega] at both
    exact both

theorem repeat_trace {m t p d : ℕ} {s : State} (hm : 2 ≤ m) (hp : p ≠ 3)
    (hd : 6 ∣ d) (hc : check m p (p+1) s 6 t s = true)
    (hlim : t+p*d+(6+d) ≤ 2*(m+d)+1) :
    Trace ((m+d)^2+(t+p*d)) (6+d) (s.shift d) (s.shift d)
      (fun k => (1+d/6)*counts m 6 t s k) := by
  have rep : ∀ r : ℕ, 6*r ≤ d →
      Trace ((m+d)^2+(t+p*d)) (6+6*r) (s.shift d) (s.shift d)
        (fun k => (1+r)*counts m 6 t s k) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h := lift_trace (d:=d) (h:=p*d) hm (Or.inl hp) le_rfl (by nlinarith) hc (by omega)
      simpa using h
    | succ r ih =>
      intro hr
      have head := ih (by omega)
      have tail := lift_trace (d:=d) (h:=p*d+6*(r+1)) hm (Or.inl hp) (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) hc (by omega)
      rw [show (m+d)^2+(t+(p*d+6*(r+1))) =
        (m+d)^2+(t+p*d)+(6+6*r) by omega] at tail
      rw [show 6+6*(r+1) = 6+6*r+6 by omega]
      exact (head.join tail).relabel ⟨rfl,rfl,rfl,le_rfl⟩ (fun j => by ring)
  obtain ⟨r, hr⟩ := hd
  have h := rep r (by omega)
  rwa [← hr, show r = d/6 by omega] at h




end A372983.Family
