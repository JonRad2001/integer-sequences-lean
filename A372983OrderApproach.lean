import A372983OrderStill

/-!
While the minimal entry is fixed at D, the two other entries of its
parity cannot stay a definite distance from D for many steps.
-/

namespace A372983.Order

open A372983.General

variable {b : ℕ → ℕ} {N D H E i K M : ℕ}

theorem Arena.large_after (a : Arena b N D H) (hi : Live N D H 1000 i) (hj : i+3 ≤ N)
    (hu : b i ≤ K*D) : H ≤ 2*K*b (i+3) := by
  have hh := (a.between hi hj).1
  have hp := a.big
  refine Nat.le_of_mul_le_mul_left (show D*H ≤ D*(2*K*b (i+3)) from ?_) (by omega)
  calc
    _ ≤ 2*(b i*b (i+3)) := hh
    _ ≤ 2*(K*D*b (i+3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
    _ = _ := by ring

theorem Arena.rise (a : Arena b N D H) (hi : Live N D H 1000 i) (ht : i+6 ≤ N)
    (hk : K=100 ∨ K=101) (hB : 100*b (i+2) ≤ K*D)
    (hC : (K+1)*D ≤ 100*b (i+4)) (hs : 1000*(b i+b (i+2)) ≤ H) :
    b i < b (i+6) := by
  have hy : 1000*(b (i+1)*b (i+4)) ≤ 1001*(D*H) :=
    (a.prod (i+1) (by unfold Live at hi ⊢;omega) (by omega)).2
  have hz : 999*(D*H) ≤ 1000*(b (i+2)*b (i+5)) :=
    (a.prod (i+2) (by unfold Live at hi ⊢;omega) (by omega)).1
  have hd := a.big
  have hy' : 10*(K+1)*b (i+1) ≤ 1001*H := by
    refine Nat.le_of_mul_le_mul_left (show D*(10*(K+1)*b (i+1)) ≤ D*(1001*H) from ?_)
      (by omega)
    have hh := Nat.mul_le_mul_left (10*b (i+1)) hC
    nlinarith only [hh,hy]
  have hz' : 999*H ≤ 10*K*b (i+5) := by
    refine Nat.le_of_mul_le_mul_left (show D*(999*H) ≤ D*(10*K*b (i+5)) from ?_) (by omega)
    have hh := Nat.mul_le_mul_right (10*b (i+5)) hB
    nlinarith only [hh,hz]
  have hp := a.positive hi
  have hl := (a.law.rel i hp).2
  have hu : i+4+b (i+4)+b (i+5) < b (i+3)*b (i+6) := (a.law.rel (i+3) (by omega)).1
  by_contra! h'
  have := Nat.mul_le_mul_left (b (i+3)) h'
  rw [Nat.mul_comm (b (i+3)) (b i)] at this
  rcases hk with rfl|rfl <;> omega

private theorem fixed_product {A W : ℕ} (hA : D < A) (he : E ≤ D)
    (hl : E*(D*H) ≤ E*(A*W)+D*H) :
    E*(D*W)+E*H ≤ E*(A*W)+2*H := by
  have ha : A+D*(D+1) ≤ A*(D+1) := by
    have := Nat.mul_le_mul_left D (show D+1 ≤ A by omega)
    nlinarith
  have hu := Nat.mul_le_mul_right (E*W) ha
  have hv := Nat.mul_le_mul_right H he
  refine Nat.le_of_mul_le_mul_left
    (show (D+1)*(E*(D*W)+E*H) ≤ (D+1)*(E*(A*W)+2*H) from ?_) (by omega)
  nlinarith only [hl,hu,hv,Nat.zero_le H,Nat.zero_le (D*H)]

theorem Fine.hold (f : Fine b N D H E) (hi : Live N D H 1000 i) (ht : i+6 ≤ N)
    (he : 20*M ≤ E) (hA : D ≤ b i) (hB : b (i+2) ≤ M*D)
    (hC : D ≤ b (i+4)) (hD : b (i+6)=D) (hs : E*(b i+b (i+2)) ≤ H) :
    b i=D := by
  have a := f.toArena
  have hd := a.big
  have hh := a.spread
  have hy : E*(b (i+1)*b (i+4)) ≤ E*(D*H)+D*H :=
    (f.sharp (i+1) (by unfold Live at hi ⊢;omega) (by omega)).2
  have hy' : E*b (i+1) ≤ E*H+H := by
    refine Nat.le_of_mul_le_mul_left
      (show D*(E*b (i+1)) ≤ D*(E*H+H) from ?_) (by omega)
    have hu := Nat.mul_le_mul_left (E*b (i+1)) hC
    nlinarith only [hy,hu]
  have hz : H ≤ 2*M*b (i+5) :=
    a.large_after (i:=i+2) (by unfold Live at hi ⊢;omega) (by omega) hB
  have hz' : 10*H ≤ E*b (i+5) := by
    have hu := Nat.mul_le_mul_right (b (i+5)) he
    nlinarith only [hz,hu]
  by_contra! h'
  have hgt : D < b i := by omega
  have ha := fixed_product hgt f.digits (f.sharp i hi (by omega)).1
  have hp := a.positive hi
  have hl := (a.law.rel i hp).2
  have hr : i+4+b (i+4)+b (i+5) < b (i+3)*b (i+6) :=
    (a.law.rel (i+3) (by omega)).1
  rw [hD,Nat.mul_comm (b (i+3)) D] at hr
  have ht' : b i*b (i+3)+b (i+5) ≤ D*b (i+3)+b (i+1)+(b i+b (i+2)) := by omega
  have hu := Nat.mul_le_mul_left E ht'
  nlinarith only [ha,hy',hz',hs,hu,show 0<H by omega]

def endCap (K : ℕ) := 2000*(amp K*K+K+1)

theorem Fine.walk_bound (f : Fine b N D H E) (he : endCap K ≤ E)
    {o j : ℕ} (ho : o ≤ 4) (hj : j ≤ K*D) (h0 : b (N-o) ≤ K*D) :
    D ≤ b (N-o-6*j) ∧ b (N-o-6*j) ≤ amp K*K*D := by
  have a := f.toArena
  have hd := a.big
  have hs := a.size
  have hh := a.span_high
  have hv := f.height
  have hu := Nat.mul_le_mul_right D he
  unfold endCap at hu
  rw [Nat.mul_assoc 2000, Nat.add_mul,Nat.add_mul,Nat.one_mul] at hu
  have hp : Live N D H 1000 (N-o-6*j) := by unfold Live;omega
  have hw := (a.walk hp hj (by omega)).2
  rw [show N-o-6*j+6*j=N-o by omega] at hw
  refine ⟨f.record _ (by omega) (by omega),?_⟩
  rw [Nat.mul_assoc (amp K)]
  exact hw.trans (Nat.mul_le_mul_left _ h0)

theorem Fine.no_full (f : Fine b N D H E) (he : endCap K ≤ E)
    (hH : E*E*D ≤ H) (hk : 1 ≤ K)
    (hb : b (N-4) ≤ K*D) (hc : b (N-2) ≤ K*D) : False := by
  have a := f.toArena
  let M := amp K*K
  have hd := a.big
  have hs := a.size
  have hh := a.span_high
  have hv := f.height
  have hM : 20*M ≤ E := by unfold M; unfold endCap at he;omega
  have hK : 20*K ≤ E := by unfold endCap at he;omega
  have hD : 1000 ≤ E := by unfold endCap at he;omega
  have hwin : 20*(K*D) ≤ H := by
    have hu := Nat.mul_le_mul_right D hK
    rw [Nat.mul_assoc] at hu
    exact hu.trans hv
  have limit {u v : ℕ} (h1 : u ≤ M*D) (h2 : v ≤ M*D) : E*(u+v) ≤ H := by
    have hx : u+v ≤ E*D := by
      have := Nat.mul_le_mul_right D hM
      rw [Nat.mul_assoc] at this
      omega
    rw [Nat.mul_assoc] at hH
    exact (Nat.mul_le_mul_left _ hx).trans hH
  have limit' {u v : ℕ} (h1 : u ≤ M*D) (h2 : v ≤ M*D) : 1000*(u+v) ≤ H :=
    (Nat.mul_le_mul_right _ hD).trans (limit h1 h2)
  have hbase : b (N-0) ≤ K*D := by
    have h := Nat.mul_le_mul_right D hk
    simpa [a.head] using h
  have fall : ∀ j : ℕ, j ≤ K*D → b (N-6*j)=D ∧ b (N-2-6*j)+j ≤ b (N-2) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨a.head,le_rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨h0,hj'⟩ := ih (by omega)
      let x := N-2-6*(j+1)
      have hx : x+8=N-6*j := by unfold x;omega
      have ht : x+8 ≤ N := by omega
      have hw : Live N D H 1000 x := by unfold Live x;omega
      have hu : Live N D H 100 (x+8) := by unfold Live x;omega
      have hA := f.walk_bound he (o:=0) (by decide) hj hbase
      have hB := f.walk_bound he (o:=4) (by decide) (j:=j) (by omega) hb
      have hC := f.walk_bound he (o:=2) (by decide) (j:=j) (by omega) hc
      have hC' := f.walk_bound he (o:=2) (by decide) hj hc
      rw [show N-0-6*(j+1)=x+2 by unfold x;omega] at hA
      rw [show N-4-6*j=x+4 by unfold x;omega] at hB
      rw [show N-2-6*j=x+6 by unfold x;omega] at hC hj'
      rw [← hx] at h0
      have hD' : b (x+2)=D := f.hold (i:=x+2) (by unfold Live at hw ⊢;omega) ht hM
        hA.1 hB.2 hC.1 h0 (limit hA.2 hB.2)
      have hlarge : 101*D < 100*b (x+4) := by
        by_contra! hsmall
        have hgreater : 102*D < 100*b (x+6) := by
          by_contra! h'
          apply a.not_close hu
          · rw [show x+8-4=x+4 by omega];omega
          · rw [show x+8-2=x+6 by omega];exact h'
          · rw [h0];omega
        have hgt : b (x+2) < b (x+8) := a.rise (i:=x+2) (by unfold Live at hw ⊢;omega) ht
          (K:=101) (by decide) hsmall hgreater.le (limit' hA.2 hB.2)
        omega
      have hfall : b x < b (x+6) := a.rise hw (by omega) (K:=100) (by decide)
        (by rw [hD']) hlarge.le (limit' hC'.2 hA.2)
      rw [show N-6*(j+1)=x+2 by unfold x;omega]
      exact ⟨hD',show b x+(j+1) ≤ b (N-2) by omega⟩
  have hlast := (fall (K*D) le_rfl).2
  have := a.law.pos (N-2-6*(K*D))
  omega



end A372983.Order
