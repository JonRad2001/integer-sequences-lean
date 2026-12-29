import A372983Entry

/-!
The initial middle value may lie anywhere from min(x,z) to x*z.
This includes all positive nondecreasing or nonincreasing triples.
Zeros in the subsequent recurrence are permitted.
-/

namespace A372983.Family

def Starts (f : ℕ → ℕ) : Prop :=
  1 ≤ f 1 ∧ 1 ≤ f 2 ∧ 1 ≤ f 3 ∧ min (f 1) (f 3) ≤ f 2 ∧ f 2 ≤ f 1 * f 3

theorem advance_attached {f : ℕ → ℕ} (hr : Rec f) {n : ℕ} (hn : 4 ≤ n)
    {s : State} (hi : Attached f n s) (l : ℕ) :
    Attached f (n+l) (advance l n s) := by
  induction l generalizing n s with
  | zero => exact hi
  | succ l ih =>
    rw [advance,show n+(l+1)=n+1+l by omega]
    exact ih (by omega) (hi.feed hr hn)

def AtCheckpoint (f : ℕ → ℕ) (n : ℕ) (codes : List ℕ) : Prop :=
  ∃ k ∈ codes, Attached f n ⟨k/10000,k/100%100,k%100,0⟩

theorem ready_ok {f : ℕ → ℕ} (hr : Rec f) {n : ℕ} (hn : 4 ≤ n)
    {s : State} (hi : Attached f n s) {l : ℕ} {target : List ℕ}
    (hc : ready target l n s.x s.y s.z = true) : AtCheckpoint f (n+l) target := by
  induction l generalizing n s with
  | zero =>
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc
    obtain ⟨⟨hy,hz⟩,hm⟩ := hc
    refine ⟨_,hm,hi.weaken ?_⟩
    change s.x=(10000*s.x+100*s.y+s.z)/10000 ∧ s.y=(10000*s.x+100*s.y+s.z)/100%100 ∧
        s.z=(10000*s.x+100*s.y+s.z)%100 ∧ 0 ≤ s.peak
    omega
  | succ l ih =>
    have force (a : ℕ) (g : ℕ → Bool) : forceNat a g = g a := by cases a <;> rfl
    rw [ready,force] at hc
    rw [show n+(l+1)=n+1+l by omega]
    exact ih (by omega) (hi.feed hr hn) hc

theorem next_checkpoint {f : ℕ → ℕ} (hr : Rec f) {n : ℕ} (hn : 4 ≤ n)
    {src target : List ℕ} (hi : AtCheckpoint f n src) {l : ℕ}
    (hc : checkL src target n l = true) : AtCheckpoint f (n+l) target := by
  obtain ⟨k,hk,h⟩ := hi
  unfold checkL at hc
  exact ready_ok hr hn h (List.all_eq_true.mp hc k hk)

/-- The three bounds are sufficient, with no restriction on the earlier peak. -/
theorem enter_box {f : ℕ → ℕ} (hr : Rec f) (hc : f 6 ≤ 6) (hd : f 7 ≤ 17)
    (he : f 8 ≤ 31) : ∃ i : Fin 8, Attached f 576 (phase i) := by
  have ha : Attached f 9 ⟨f 6,f 7,f 8,0⟩ := ⟨rfl,rfl,rfl,1,by decide,by decide,Nat.zero_le _⟩
  have h24 : AtCheckpoint f 24 S24 := ready_ok hr (by decide) ha
    (reach24 ⟨f 6,by omega⟩ ⟨f 7,by omega⟩ ⟨f 8,by omega⟩)
  have h100 : AtCheckpoint f 100 S100 := next_checkpoint hr (by decide) h24 reach100
  have h196 : AtCheckpoint f 196 S196 := next_checkpoint hr (by decide) h100 reach196
  have h324 : AtCheckpoint f 324 S324 := next_checkpoint hr (by decide) h196 reach324
  have h570 : AtCheckpoint f 570 S570 := next_checkpoint hr (by decide) h324 reach570
  obtain ⟨k,hk,h⟩ := h570
  have hw := List.all_eq_true.mp reach576 k hk
  simp only [finish, decide_eq_true_eq] at hw
  obtain ⟨i,hi⟩ := hw
  exact ⟨i,(advance_attached hr (by decide) h 6).weaken hi⟩

theorem five_steps {x y z a b c d e : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hl : min x z ≤ y) (hu : y ≤ x*z)
    (ha : a=(y+z+4)/(x+1)) (hb : b=(z+a+5)/(y+1)) (hc : c=(a+b+6)/(z+1))
    (hd : d=(b+c+7)/(a+1)) (he : e=(c+d+8)/(b+1)) :
    c ≤ 6 ∧ d ≤ 17 ∧ e ≤ 31 := by
  have amax : a < z+3 := by
    rw [ha,Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith
  have bmax : b < z+4 := by
    rw [hb,Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith [Nat.mul_le_mul_right z hy]
  have cmax : c < 7 := by
    rw [hc,Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have b' : b ≤ 2*a+4 := by
    rcases min_le_iff.mp hl with h | h
    · have hq : y+z+4 < (x+1)*(a+1) := by
        rw [ha]
        exact Nat.lt_mul_div_succ _ (by omega)
      have hq' := hq.trans_le (Nat.mul_le_mul_right (a+1) (show x+1 ≤ y+1 by omega))
      have ht : b < 2*a+2 := by
        rw [hb,Nat.div_lt_iff_lt_mul (by omega)]
        nlinarith [Nat.zero_le (a*y)]
      omega
    · have ht : b < 5 := by
        rw [hb,Nat.div_lt_iff_lt_mul (by omega)]
        omega
      omega
  have dmax : d < 18 := by
    rw [hd,Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have emax := Nat.div_le_self (c+d+8) (b+1)
  omega

theorem entry {f : ℕ → ℕ} (hr : Rec f) (hi : Starts f) :
    ∃ i : Fin 8, Attached f 576 (phase i) := by
  obtain ⟨hx,hy,hz,hl,hu⟩ := hi
  have h4 : f 4 = (f 2+f 3+4)/(f 1+1) := (hr 4 (by decide)).trans
    (by change (f 3+f 2+4)/(f 1+1) = _; rw [Nat.add_comm (f 3)])
  have h5 : f 5 = (f 3+f 4+5)/(f 2+1) := (hr 5 (by decide)).trans
    (by change (f 4+f 3+5)/(f 2+1) = _; rw [Nat.add_comm (f 4)])
  have h6 : f 6 = (f 4+f 5+6)/(f 3+1) := (hr 6 (by decide)).trans
    (by change (f 5+f 4+6)/(f 3+1) = _; rw [Nat.add_comm (f 5)])
  have h7 : f 7 = (f 5+f 6+7)/(f 4+1) := (hr 7 (by decide)).trans
    (by change (f 6+f 5+7)/(f 4+1) = _; rw [Nat.add_comm (f 6)])
  have h8 : f 8 = (f 6+f 7+8)/(f 5+1) := (hr 8 (by decide)).trans
    (by change (f 7+f 6+8)/(f 5+1) = _; rw [Nat.add_comm (f 7)])
  obtain ⟨hc,hd,he⟩ := five_steps hx hy hz hl hu h4 h5 h6 h7 h8
  exact enter_box hr hc hd he




end A372983.Family
