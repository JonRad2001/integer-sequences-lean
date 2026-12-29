import A372983GeneralEnergy

/-!
No long stretch of three repeating small entries on one parity.
All quantities are natural numbers, including the remainders.
-/

namespace A372983.Order

open A372983.General

structure Plateau (D H p : ℕ) (l h r : ℕ → ℕ) : Prop where
  big : 1073741824 ≤ D
  spread : 100*D ≤ H
  power : H ≤ D^12
  low : ∀ j, j ≤ 10*D+5 → D ≤ 2*l j ∧ l j ≤ 2*D
  high : ∀ j, j ≤ 10*D+5 → 9*H ≤ 10*h j ∧ 10*h j ≤ 11*H
  cycle : ∀ j, j ≤ 10*D → l (j+3)=l j
  rem : ∀ j, j ≤ 10*D → 1 ≤ r j ∧ r j ≤ l j
  rel : ∀ j, j ≤ 10*D → l j*h (j+1)=p+2*j+1+h j+l (j+1)+r j
  back : ∀ j, j ≤ 10*D → p+2*j+4+l (j+2)+h (j+2) < h (j+1)*l j

variable {D H p : ℕ} {l h r : ℕ → ℕ}

def Close (h : ℕ → ℕ) (j B : ℕ) : Prop :=
  h (j+3) ≤ h j+B ∧ h j ≤ h (j+3)+B

theorem Plateau.jump (s : Plateau D H p l h r) (j : ℕ) (hj : j+3 ≤ 10*D) :
    l j*h (j+4)+h j+r j = l j*h (j+1)+6+h (j+3)+r (j+3) := by
  have ha := s.rel j (by omega)
  have hb : l (j+3)*h (j+4)=p+2*(j+3)+1+h (j+3)+l (j+4)+r (j+3) :=
    s.rel (j+3) hj
  rw [s.cycle j (by omega),show l (j+4)=l (j+1) from s.cycle (j+1) (by omega)] at hb
  omega

theorem Plateau.estimate (s : Plateau D H p l h r) {j B K : ℕ} (hj : j+3 ≤ 10*D)
    (hc : Close h j B) (hk : B+6 ≤ l j*K) :
    Close h (j+1) K := by
  have hjump := s.jump j hj
  have hr := s.rem j (by omega)
  have ht := s.rem (j+3) hj
  rw [s.cycle j (by omega)] at ht
  unfold Close at hc ⊢
  change h (j+4) ≤ h (j+1)+K ∧ h (j+1) ≤ h (j+4)+K
  constructor
  · by_contra! hh
    have := Nat.mul_le_mul_left (l j) (show h (j+1)+K+1 ≤ h (j+4) by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at this
    omega
  · by_contra! hh
    have := Nat.mul_le_mul_left (l j) (show h (j+4)+K+1 ≤ h (j+1) by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at this
    omega

theorem Plateau.shrink (s : Plateau D H p l h r) (j k : ℕ) (hj : j+k=12) :
    Close h j (4^(j+1)*D^k) := by
  have hd := s.big
  induction j generalizing k with
  | zero =>
    have h0 := s.high 0 (by omega)
    have h3 := s.high 3 (by omega)
    have hp := s.power
    rw [show k=12 by omega]
    change h 3 ≤ h 0+4*D^12 ∧ h 0 ≤ h 3+4*D^12
    omega
  | succ j ih =>
    have h1 := ih (k+1) (by omega)
    refine s.estimate (by omega) h1 ?_
    have hl := (s.low j (by omega)).1
    have hp : 1 ≤ 4^(j+1)*D^k := Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide))
      (Nat.one_le_pow _ _ (by omega))
    have hu := Nat.mul_le_mul_left (4^(j+1)*D^k) hl
    have hv := Nat.mul_le_mul_right D hp
    rw [pow_succ D, pow_succ 4 (j+1)]
    nlinarith

theorem Plateau.increment (s : Plateau D H p l h r) {j : ℕ} (hj : 14 ≤ j)
    (ht : j+3 ≤ 10*D) : h j ≤ h (j+3) ∧ h (j+3) ≤ h j+1 := by
  have hd := s.big
  have hc : Close h 13 1 := by
    refine s.estimate (j:=12) (by omega) (s.shrink 12 0 rfl) ?_
    have hl := (s.low 12 (by omega)).1
    norm_num
    omega
  have hh : ∀ i, 13 ≤ i → i ≤ 10*D-2 → Close h i 1 := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact fun _ => hc
    | succ i hi ih =>
      intro hi'
      refine s.estimate (by omega) (ih (by omega)) ?_
      have hl := (s.low i (by omega)).1
      omega
  have hu := hh j (by omega) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have hv := hh i (by omega) (by omega)
  have he := s.jump i (by omega)
  have hr := s.rem i (by omega)
  have ht' := s.rem (i+3) (by omega)
  rw [s.cycle i (by omega)] at ht'
  refine ⟨?_,hu.1⟩
  change h (i+1) ≤ h (i+4)
  by_contra! h'
  have hm := Nat.mul_le_mul_left (l i) (show h (i+4)+1 ≤ h (i+1) by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  unfold Close at hv
  omega

def Phase (l : ℕ → ℕ) (j : ℕ) : Prop :=
  (l j=l (j+1) ∧ l (j+1)=l (j+2)) ∨ l (j+1)<l (j+2)

theorem Plateau.phase (s : Plateau D H p l h r) :
    ∃ j, 16 ≤ j ∧ j ≤ 18 ∧ Phase l j := by
  have hd := s.big
  have he := s.cycle 17 (by omega)
  change l 20=l 17 at he
  by_cases ha : l 17 < l 18
  · exact ⟨16,by decide,by decide,Or.inr ha⟩
  by_cases hb : l 18 < l 19
  · exact ⟨17,by decide,by decide,Or.inr hb⟩
  by_cases hc : l 19 < l 20
  · exact ⟨18,by decide,by decide,Or.inr hc⟩
  exact ⟨17,by decide,by decide,Or.inl ⟨show l 17=l 18 by omega,show l 18=l 19 by omega⟩⟩

theorem Plateau.phase_next (s : Plateau D H p l h r) {j : ℕ}
    (ht : j+5 ≤ 10*D) (hp : Phase l j) : Phase l (j+3) := by
  unfold Phase
  rw [s.cycle j (by omega),show l (j+3+1)=l (j+1) from s.cycle (j+1) (by omega),
    show l (j+3+2)=l (j+2) from s.cycle (j+2) (by omega)]
  exact hp

theorem Plateau.constant_step (s : Plateau D H p l h r) {j : ℕ}
    (ht : j+1 ≤ 10*D) (he : l j=l (j+1)) : h (j+2) ≤ h (j+1) := by
  have hb := s.back j (by omega)
  have he' : l (j+1)*h (j+2)=p+2*(j+1)+1+h (j+1)+l (j+2)+r (j+1) :=
    s.rel (j+1) ht
  have hu := (s.rem (j+1) ht).2
  rw [he,Nat.mul_comm (h (j+1))] at hb
  by_contra! h'
  have := Nat.mul_le_mul_left (l (j+1)) (show h (j+1)+1 ≤ h (j+2) by omega)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

theorem Plateau.large_remainder (s : Plateau D H p l h r) {j : ℕ}
    (ht : j+1 ≤ 10*D) (hj : 1 ≤ j) (he : l (j+1)<l (j+2)) : 8 ≤ r j := by
  have hl := s.high j (by omega)
  have hl' := s.high (j+1) (by omega)
  have hu := s.high (j-1) (by omega)
  have ha := (s.low j (by omega)).2
  have hb := (s.low (j+1) (by omega)).2
  have hc := (s.low (j+2) (by omega)).2
  have hr := (s.rem (j-1) (by omega)).2
  have hw : l (j-1)=l (j+2) := by
    rw [← s.cycle (j-1) (by omega),show j-1+3=j+2 by omega]
  rw [hw] at hr
  have h1 := s.rel (j-1) (by omega)
  rw [hw,show j-1+1=j by omega] at h1
  have h2 : l (j+1)*h (j+2) = p+2*(j+1)+1+h (j+1)+l (j+2)+r (j+1) :=
    s.rel (j+1) ht
  have hd := s.big
  have hs := s.spread
  have hdif : h j+8 < h (j+2) := by
    by_contra! hh
    have hu1 := Nat.mul_le_mul_right (h j) (show l (j+1)+1 ≤ l (j+2) by omega)
    rw [Nat.add_mul,Nat.one_mul] at hu1
    have hu2 := Nat.mul_le_mul_left (l (j+1)) hh
    rw [Nat.mul_add] at hu2
    omega
  have hh := s.rel j (by omega)
  have hh' := s.back j (by omega)
  rw [Nat.mul_comm (h (j+1)) (l j)] at hh'
  omega

theorem Plateau.drop (s : Plateau D H p l h r) {j : ℕ}
    (hj : 14 ≤ j) (ht : j+5 ≤ 10*D) (hp : Phase l j) : r (j+3)+6 ≤ r j := by
  have hh := s.increment hj (by omega)
  have he := s.jump j (by omega)
  have hr := (s.rem (j+3) (by omega)).2
  rw [s.cycle j (by omega)] at hr
  have hz : h (j+4) ≤ h (j+1) := by
    rcases hp with ⟨hl,hm⟩|hl
    · have h0 := s.constant_step (by omega) hl
      have h1 := s.constant_step (by omega) hm
      have h2 := s.constant_step (j:=j+2) (by omega)
        (hm.symm.trans (hl.symm.trans (s.cycle _ (by omega)).symm))
      exact h2.trans (h1.trans h0)
    · have h8 := s.large_remainder (by omega) (by omega) hl
      by_contra! h'
      have := Nat.mul_le_mul_left (l j) (show h (j+1)+1 ≤ h (j+4) by omega)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
  have hv := Nat.mul_le_mul_left (l j) hz
  have hh1 := hh.1
  omega

theorem Plateau.impossible (s : Plateau D H p l h r) : False := by
  obtain ⟨j,hj,hj',hp⟩ := s.phase
  have hd := s.big
  have hh : ∀ i : ℕ, i ≤ D →
      Phase l (j+3*i) ∧ r (j+3*i)+6*i ≤ r j := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨hp,le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨h0,h1⟩ := ih (by omega)
      have ht : j+3*i+5 ≤ 10*D := by omega
      have h2 := s.drop (by omega) ht h0
      rw [show j+3*(i+1)=j+3*i+3 by omega]
      exact ⟨s.phase_next ht h0,by omega⟩
  have hr := (s.rem j (by omega)).2
  have hl := (s.low j (by omega)).2
  have := (hh D le_rfl).2
  omega



end A372983.Order
