import A372983OrderWindow
import A372983OrderPlateau

/-!
A run of low entries on one parity is monotone, lane by lane, if
all three are sufficiently close to the record scale. A long run
would force the forbidden repeating triple.
-/

namespace A372983.Order

open A372983.General

variable {b : ℕ → ℕ} {N D H i p : ℕ}

theorem Arena.high_neighbor (a : Arena b N D H) (hi : Live N D H 1000 i)
    (hj : i+3 ≤ N) (hl : 100*b (i+3) ≤ 102*D) : 9*H ≤ 10*b i := by
  have hh := (a.prod i hi hj).1
  have ht := Nat.mul_le_mul_left (b i) hl
  have hd := a.big
  refine Nat.le_of_mul_le_mul_left (show D*(9*H) ≤ D*(10*b i) from ?_) (by omega)
  nlinarith only [hh,ht,Nat.zero_le (D*H),Nat.zero_le (D*b i)]

theorem Arena.no_fall (a : Arena b N D H) (hi : Live N D H 1000 i)
    (hj : i+6 ≤ N) (h2 : 100*b (i+2) ≤ 102*D) (h6 : 100*b (i+6) ≤ 102*D) :
    b i ≤ b (i+6) := by
  have hu : b i ≤ 2*(2*D) := a.earlier hi hj (by omega)
  have hl := a.high_neighbor (i:=i+3) (by unfold Live at hi ⊢;omega) hj h6
  have h1 := (a.values (i+1) (by unfold Live at hi ⊢;omega)).2
  have h5 : 9*H ≤ 10*b (i+5) := by
    have hh := (a.prod (i+2) (by unfold Live at hi ⊢;omega) (by omega)).1
    change 999*(D*H) ≤ 1000*(b (i+2)*b (i+5)) at hh
    have ht := Nat.mul_le_mul_right (b (i+5)) h2
    have hd := a.big
    refine Nat.le_of_mul_le_mul_left
      (show D*(9*H) ≤ D*(10*b (i+5)) from ?_) (by omega)
    nlinarith only [hh,ht,Nat.zero_le (D*H),Nat.zero_le (D*b (i+5))]
  have hh := a.spread
  have hp := a.positive hi
  have hx := (a.law.rel i hp).2
  have hy : i+4+b (i+4)+b (i+5) < b (i+3)*b (i+6) := (a.law.rel (i+3) (by omega)).1
  by_contra! h'
  have := Nat.mul_le_mul_right (b (i+3)) (show b (i+6)+1 ≤ b i by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (b (i+6)) (b (i+3))] at this
  omega

theorem Arena.no_repeat (a : Arena b N D H) (hp : Live N D H 1000 p)
    (ht : p+30*D ≤ N)
    (hl : ∀ j, j ≤ 12*D → 100*b (p+2*j) ≤ 102*D)
    (he : ∀ j, j ≤ 10*D → b (p+2*j+6)=b (p+2*j)) : False := by
  let l := fun j => b (p+2*j)
  let h := fun j => b (p+2*j+1)
  let r := fun j => l j*h (j+1) - (p+2*j+1+h j+l (j+1))
  have hd := a.big
  have hx := a.positive hp
  have hrel (j : ℕ) :
      p+2*j+1+h j+l (j+1) < l j*h (j+1) ∧
      l j*h (j+1) ≤ p+2*j+1+h j+l (j+1)+l j := by
    unfold h l
    rw [show p+2*(j+1)=p+2*j+2 by omega,show p+2*j+2+1=p+2*j+3 by omega]
    exact a.law.rel (p+2*j) (by omega)
  apply Plateau.impossible (p:=p) (l:=l) (h:=h) (r:=r) (D:=D) (H:=H)
  refine ⟨hd,by have := a.spread;omega,a.power,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    have := a.half (i:=p+2*j) (by unfold Live at hp ⊢;omega)
    exact ⟨this,show b (p+2*j) ≤ 2*D by have := hl j (by omega);omega⟩
  · intro j hj
    have hi : Live N D H 1000 (p+2*j+1) := by unfold Live at hp ⊢;omega
    have hw := hl (j+2) (by omega)
    rw [show p+2*(j+2)=p+2*j+1+3 by omega] at hw
    have hh := a.high_neighbor hi (by omega) hw
    have := (a.values _ hi).2
    exact ⟨hh,show 10*b (p+2*j+1) ≤ 11*H by omega⟩
  · intro j hj
    unfold l
    rw [show p+2*(j+3)=p+2*j+6 by omega, he j hj]
  · intro j _
    have := hrel j
    unfold r
    omega
  · intro j _
    have := hrel j
    unfold r
    omega
  · intro j hj
    have hu := (a.law.rel (p+2*j+3) (by omega)).1
    change p+2*j+4+b (p+2*j+4)+b (p+2*j+5) < b (p+2*j+3)*b (p+2*j+6) at hu
    rw [he j hj] at hu
    unfold h l
    rw [show p+2*(j+2)=p+2*j+4 by omega,show p+2*(j+1)+1=p+2*j+3 by omega]
    exact hu

def tripleSum (b : ℕ → ℕ) (p j : ℕ) :=
  b (p+2*j)+b (p+2*(j+1))+b (p+2*(j+2))

theorem Arena.sum_mono (a : Arena b N D H) (hp : Live N D H 1000 p)
    {s : ℕ} (ht : p+2*s+4 ≤ N)
    (hl : ∀ j, j ≤ s+2 → 100*b (p+2*j) ≤ 102*D)
    (j : ℕ) (hj : j<s) :
    tripleSum b p j ≤ tripleSum b p (j+1) := by
  have he := a.no_fall (i:=p+2*j) (by unfold Live at hp ⊢;omega) (by omega)
    (by rw [show p+2*j+2=p+2*(j+1) by omega];exact hl _ (by omega))
    (by rw [show p+2*j+6=p+2*(j+3) by omega];exact hl _ (by omega))
  unfold tripleSum
  change _ ≤ b (p+2*(j+1))+b (p+2*(j+2))+b (p+2*(j+3))
  rw [show p+2*j+6=p+2*(j+3) by omega] at he
  omega

theorem Arena.sum_lt (a : Arena b N D H) (hp : Live N D H 1000 p)
    {s : ℕ} (ht : p+2*s+4 ≤ N)
    (hl : ∀ j, j ≤ s+2 → 100*b (p+2*j) ≤ 102*D)
    (k : ℕ) (hk : k+15*D ≤ s) :
    tripleSum b p k < tripleSum b p (k+15*D) := by
  have hd := a.big
  have hm (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s) :
      tripleSum b p i ≤ tripleSum b p j := by
    induction j,hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans (a.sum_mono hp ht hl j (by omega))
  by_contra! h'
  apply a.no_repeat (p:=p+2*k) (by unfold Live at hp ⊢;omega) (by omega)
  · intro j hj
    rw [show p+2*k+2*j=p+2*(k+j) by omega]
    exact hl _ (by omega)
  · intro j hj
    let i := k+j
    have hu := hm k i (by unfold i;omega) (by unfold i;omega)
    have hv := hm (i+1) (k+15*D) (by unfold i;omega) hk
    have he := a.sum_mono hp ht hl i (by unfold i;omega)
    have hf : tripleSum b p i=tripleSum b p (i+1) := by omega
    unfold tripleSum at hf
    change _ = b (p+2*(i+1))+b (p+2*(i+2))+b (p+2*(i+3)) at hf
    rw [show p+2*k+2*j=p+2*i by unfold i;omega,show p+2*i+6=p+2*(i+3) by omega]
    omega

theorem Arena.no_gentle (a : Arena b N D H) (hp : Live N D H 1000 p)
    (ht : p+2*(60*(D*D))+4 ≤ N)
    (h0 : 100*b (p+2*(60*(D*D))) ≤ 102*D)
    (h1 : 100*b (p+2*(60*(D*D))+2) ≤ 102*D)
    (h2 : 100*b (p+2*(60*(D*D))+4) ≤ 102*D) : False := by
  let s := 60*(D*D)
  have he : ∀ r j, r+j=s+2 → 100*b (p+2*j) ≤ 102*D := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro j hj
      by_cases hg : s ≤ j
      · rcases show j=s ∨ j=s+1 ∨ j=s+2 by omega with h'|h'|h'
        · rw [h'];exact h0
        · rw [h',show p+2*(s+1)=p+2*s+2 by omega];exact h1
        · rw [h',show p+2*(s+2)=p+2*s+4 by omega];exact h2
      have ha := ih (r-1) (by omega) (j+1) (by omega)
      have hd := ih (r-3) (by omega) (j+3) (by omega)
      rw [show p+2*(j+1)=p+2*j+2 by omega] at ha
      rw [show p+2*(j+3)=p+2*j+6 by omega] at hd
      have := a.no_fall (i:=p+2*j) (by unfold Live at hp ⊢; unfold s at hg;omega)
        (by unfold s at hg;omega) ha hd
      omega
  have hl : ∀ j, j ≤ s+2 → 100*b (p+2*j) ≤ 102*D :=
    fun j hj => he (s+2-j) j (by omega)
  have hu : ∀ j, j ≤ 4*D → j ≤ tripleSum b p (j*(15*D)) := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have hv : j*(15*D)+15*D ≤ s := by
        have := Nat.mul_le_mul_right (15*D) hj
        rw [Nat.add_mul,Nat.one_mul,show 4*D*(15*D)=60*(D*D) by ring] at this
        exact this
      have hh := a.sum_lt hp ht hl _ hv
      have hi := ih (by omega)
      rw [Nat.add_mul,Nat.one_mul]
      omega
  have hh := hu (4*D) le_rfl
  rw [show 4*D*(15*D)=s by unfold s;ring] at hh
  have ha := hl s (by omega)
  have hb := hl (s+1) (by omega)
  have hc := hl (s+2) (by omega)
  have hd := a.big
  unfold tripleSum at hh
  omega

theorem Arena.not_close (a : Arena b N D H) (hi : Live N D H 100 i)
    (h0 : 100*b (i-4) ≤ 102*D)
    (h1 : 100*b (i-2) ≤ 102*D)
    (h2 : 100*b i ≤ 102*D) : False := by
  let p := i-4-120*(D*D)
  have hd := a.span_pos
  have hs := a.size
  have hl : D*D ≤ span D H := Nat.le_add_left _ _
  unfold Live at hi
  have hp : Live N D H 1000 p := by unfold p Live;omega
  have he : p+2*(60*(D*D))=i-4 := by unfold p;omega
  apply a.no_gentle hp (by omega)
  · rwa [he]
  · rwa [show p+2*(60*(D*D))+2=i-2 by omega]
  · rwa [show p+2*(60*(D*D))+4=i by omega]



end A372983.Order
