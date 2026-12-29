import A372983Short
import A372983Examples

/-!
Sharp uniform thresholds on the entire admissible class.
The last record skip can occur at 40, the last lower violation at 174
and the last upper violation at 195.
-/

namespace A372983.Family

def SharpAt (f : ℕ → ℕ) (n : ℕ) : Prop :=
  (41 ≤ n → ∃ k, 1 ≤ k ∧ k < n ∧ f n ≤ f k + 1) ∧
  (175 ≤ n → n.sqrt ≤ f n+2) ∧ (196 ≤ n → f n ≤ n.sqrt+4)

def MemberAt (f : ℕ → ℕ) (n : ℕ) (codes : List ℕ) : Prop :=
  ∃ k ∈ codes, Attached f n (unpack k)

theorem audit_ok {f : ℕ → ℕ} (hr : Rec f) {n : ℕ} (hn : 4 ≤ n)
    {s : State} (hi : Attached f n s) {l : ℕ} {target : List ℕ}
    (hc : audit target l n s = true) :
    MemberAt f (n+l) target ∧ ∀ t, n ≤ t → t < n+l → SharpAt f t := by
  induction l generalizing n s with
  | zero =>
    rw [audit, List.any_eq_true] at hc
    obtain ⟨k,hk,h⟩ := hc
    simp only [weaker,decide_eq_true_eq] at h
    exact ⟨⟨k,hk,hi.weaken h⟩,by intro t h1 h2; omega⟩
  | succ l ih =>
    rw [audit,Bool.and_eq_true,decide_eq_true_eq,← hi.out hr hn] at hc
    obtain ⟨⟨hp,hl,hu⟩,hh⟩ := hc
    rw [hi.out hr hn] at hh
    obtain ⟨hend,ht⟩ := ih (by omega) (hi.feed hr hn) hh
    rw [show n+(l+1)=n+1+l by omega]
    refine ⟨hend,fun t h1 h2 => ?_⟩
    by_cases h : n < t
    · exact ht t h h2
    rw [show t=n by omega]
    refine ⟨?_,?_,?_⟩
    · intro h
      obtain ⟨k,hk,hkn,hv⟩ := hi.2.2.2
      exact ⟨k,hk,hkn,by omega⟩
    · intro h
      by_contra! h'
      have q := Nat.le_sqrt'.mp (show f n+3 ≤ n.sqrt by omega)
      omega
    · intro h
      have q := Nat.le_sqrt'.mpr (hu.resolve_left (by omega))
      omega

theorem audit_list_ok {f : ℕ → ℕ} (hr : Rec f) {n : ℕ} (hn : 4 ≤ n)
    {src target : List ℕ} (hi : MemberAt f n src) {l : ℕ}
    (hc : auditList src target n l = true) :
    MemberAt f (n+l) target ∧ ∀ t, n ≤ t → t < n+l → SharpAt f t := by
  obtain ⟨k,hk,h⟩ := hi
  unfold auditList at hc
  exact audit_ok hr hn h (List.all_eq_true.mp hc k hk)

theorem ordered {f : ℕ → ℕ} (hr : Rec f) (n : ℕ) :
    f (n+4) = (f (n+2)+f (n+3)+(n+4))/(f (n+1)+1) := by
  rw [hr (n+4) (by omega)]
  change (f (n+3)+f (n+2)+(n+4))/(f (n+1)+1) = _
  rw [Nat.add_comm (f (n+3))]

theorem member17 {f : ℕ → ℕ} (hr : Rec f) (hi : Starts f) : MemberAt f 17 B17 := by
  obtain ⟨hx,hy,hz,hl,hu⟩ := hi
  obtain ⟨hc,hd,_⟩ := five_steps hx hy hz hl hu (ordered hr 0) (ordered hr 1)
    (ordered hr 2) (ordered hr 3) (ordered hr 4)
  have he : f 8 ≤ f 6 + f 7 + 8 := (ordered hr 4).le.trans (Nat.div_le_self _ _)
  have ha : Attached f 9 ⟨f 6,f 7,f 8,0⟩ := ⟨rfl,rfl,rfl,1,by decide,by decide,Nat.zero_le _⟩
  have h17 : AtCheckpoint f 17 B17 := ready_ok hr (by decide) ha
    (reach17 ⟨f 6,Nat.lt_succ_of_le hc⟩
      ⟨f 7,Nat.lt_succ_of_le hd⟩
      ⟨f 8,by change f 8 < f 6+f 7+9; omega⟩)
  obtain ⟨k,hk,h⟩ := h17
  have hu' : k < 1000000 := of_decide_eq_true (List.all_eq_true.mp first17 k hk)
  refine ⟨k,hk,h.weaken ?_⟩
  exact ⟨show k/10000=k/10000%100 by omega, rfl, rfl, show k/1000000 ≤ 0 by omega⟩

theorem sharp_uniform {f : ℕ → ℕ} (hr : Rec f) (hi : Starts f) (n : ℕ) : SharpAt f n := by
  by_cases h : 576 ≤ n
  · obtain ⟨hl,hu,hp⟩ := safe hr hi h
    exact ⟨fun _ => hp,fun _ => hl,fun _ => hu⟩
  obtain ⟨hb,h0⟩ := audit_list_ok hr (by decide) (member17 hr hi) audit100
  obtain ⟨hc,h1⟩ := audit_list_ok hr (by decide) hb audit196
  obtain ⟨hd,h2⟩ := audit_list_ok hr (by decide) hc audit324
  obtain ⟨_,h3⟩ := audit_list_ok hr (by decide) hd audit576
  by_cases h' : n < 17
  · exact ⟨by omega,by omega,by omega⟩
  by_cases h' : n < 100
  · exact h0 n (by omega) h'
  by_cases h' : n < 196
  · exact h1 n (by omega) h'
  by_cases h' : n < 324
  · exact h2 n (by omega) h'
  exact h3 n (by omega) (by omega)



theorem build_initial (s : State) (hp : s.peak ≤ s.z) :
    Attached (build s) 4 s := ⟨rfl,rfl,rfl,3,by decide,by decide,hp⟩

theorem build_eval (s : State) (hp : s.peak ≤ s.z) (l : ℕ) :
    build s (4+l) = value (4+l) (advance l 4 s) :=
  (advance_attached (build_rec s) (by decide) (build_initial s hp) l).out (build_rec s) (by omega)

theorem advance_upper {f : ℕ → ℕ} (hr : Rec f) {n : ℕ} (hn : 4 ≤ n)
    {s : State} (hi : Attached f n s) (hu : ∀ t, 1 ≤ t → t < n → f t ≤ s.peak)
    (l : ℕ) : ∀ t, 1 ≤ t → t < n+l → f t ≤ (advance l n s).peak := by
  induction l generalizing n s with
  | zero => exact hu
  | succ l ih =>
    rw [advance,show n+(l+1)=n+1+l by omega]
    refine ih (by omega) (hi.feed hr hn) ?_
    intro t ht htn
    simp only [State.feed,← hi.out hr hn]
    by_cases h : t=n
    · rw [h]; omega
    · have := hu t ht (by omega)
      omega

theorem lower_last :
    ∃ f : ℕ → ℕ, Rec f ∧ Starts f ∧ f 174 + 2 < Nat.sqrt 174 := by
  let s : State := ⟨1,4,53,0⟩
  refine ⟨build s,build_rec s,?_,?_⟩
  · change 1 ≤ (1:ℕ) ∧ 1 ≤ (4:ℕ) ∧ 1 ≤ (53:ℕ) ∧ min 1 53 ≤ (4:ℕ) ∧ 4 ≤ 1*(53:ℕ)
    decide
  · rw [show 174=4+170 by decide,build_eval s (by unfold s; decide)]
    unfold s
    decide +kernel

theorem upper_last :
    ∃ f : ℕ → ℕ, Rec f ∧ Starts f ∧ Nat.sqrt 195 + 4 < f 195 := by
  let s : State := ⟨5,6,11,0⟩
  refine ⟨build s,build_rec s,?_,?_⟩
  · change 1 ≤ (5:ℕ) ∧ 1 ≤ (6:ℕ) ∧ 1 ≤ (11:ℕ) ∧ min 5 11 ≤ (6:ℕ) ∧ 6 ≤ 5*(11:ℕ)
    decide
  · rw [show 195=4+191 by decide,build_eval s (by unfold s; decide)]
    unfold s
    decide +kernel

theorem record_last :
    ∃ f : ℕ → ℕ, Rec f ∧ Starts f ∧ ∀ t, 1 ≤ t → t < 40 → f t + 1 < f 40 := by
  let s : State := ⟨3,1,1,1⟩
  refine ⟨build s,build_rec s,?_,?_⟩
  · change 1 ≤ (3:ℕ) ∧ 1 ≤ (1:ℕ) ∧ 1 ≤ (1:ℕ) ∧ min 3 1 ≤ (1:ℕ) ∧ 1 ≤ 3*(1:ℕ)
    decide
  · have hs : Attached (build s) 4 ⟨3,1,1,3⟩ :=
      ⟨rfl,rfl,rfl,1,by decide,by decide,le_rfl⟩
    have hu : ∀ t, 1 ≤ t → t < 4 → build s t ≤ 3 := by
      intro t ht h
      rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl | rfl | rfl
      · exact le_rfl
      · exact (show (1:ℕ) ≤ 3 by decide)
      · exact (show (1:ℕ) ≤ 3 by decide)
    intro t ht h
    have hh := advance_upper (build_rec s) (by decide) hs hu 36 t ht h
    have h9 : (advance 36 4 ⟨3,1,1,3⟩).peak = 9 := by decide +kernel
    have h11 : build s 40 = 11 := by
      rw [show 40=4+36 by decide,build_eval s (by exact le_rfl)]
      unfold s
      decide +kernel
    omega





end A372983.Family
