import A372983OrderWindow
import A372983PowerDegree

/-!
A first failure of a large quadratic estimate creates a window
satisfying the quantitative hypotheses used in the descent argument.
-/

namespace A372983.Order

open A372983.General A372983.Direct A372983.Power

variable {b : ℕ → ℕ} {N D H E L K C T i : ℕ}

structure Record (b : ℕ → ℕ) (N D H E K C : ℕ) : Prop where
  law : Law b
  cap : Bound b C
  big : 1073741824 ≤ D
  spread : 1000*D ≤ H
  power : H ≤ D^12
  size : 5000000*span D H ≤ N
  head : b N=D
  min : ∀ i, i < N → i ≤ K*(b i)^2
  fail : K*D^2 < N
  left : D*H ≤ N
  right : N < D*H+D
  largeD : 14*(1000+E)*C ≤ D
  largeH : (1000+E)*(1001*span D H) ≤ D*H
  digits : E ≤ D
  strength : E ≤ K
  height : E*D ≤ H

theorem Record.lower (r : Record b N D H E K C) (hi : Live N D H 3000 i) :
    999*D ≤ 1000*b i := by
  obtain ⟨hl,hu⟩ := hi
  rcases hl.eq_or_lt with he|ht
  · rw [he,r.head];omega
  have hh := r.min i ht
  have hs := r.size
  have hf := r.fail
  by_contra! h'
  have ha := Nat.mul_le_mul h'.le h'.le
  have hb := Nat.mul_le_mul_left K ha
  have hc : 1000000*(K*(b i)^2) ≤ 998001*(K*D^2) := by
    nlinarith only [hb]
  omega

theorem Record.anchor (r : Record b N D H E K C) (hi : i ≤ N)
    (ht : N ≤ i+E*D) : D ≤ b i := by
  rcases hi.eq_or_lt with he|hl
  · rw [he,r.head]
  have hv := r.min i hl
  have hr := r.fail
  have hu := Nat.mul_le_mul_right D r.strength
  by_contra! h'
  have hh : (b i)^2+D ≤ D^2 := by
    have := Nat.mul_le_mul_right (b i) (show b i+1 ≤ D by omega)
    have := Nat.mul_le_mul_left D (show b i+1 ≤ D by omega)
    nlinarith
  have h1 := Nat.mul_le_mul_left K hh
  rw [Nat.mul_add] at h1
  omega

theorem Record.rough (r : Record b N D H E K C) (hi : Live N D H 2000 i) :
    b i ≤ 4*C*H := by
  have hs := r.size
  have hd := r.big
  have hh := r.spread
  have hw : H ≤ span D H := Nat.le_add_right _ _
  have h4 : 4 ≤ i := by unfold Live at hi;omega
  have hlo := r.lower (i:=i-3) (by unfold Live at hi ⊢;omega)
  have he := r.cap.prod (i-3) 0 (by omega) (by decide)
  rw [Nat.add_zero,show i-3+3=i by omega] at he
  have hN := r.right
  have hDh : D ≤ D*H := by
    simpa using Nat.mul_le_mul_left D (show 1 ≤ H by omega)
  have hp := he.trans (Nat.mul_le_mul_left C (show i-3 ≤ 2*(D*H) by
    unfold Live at hi;omega))
  have hl := Nat.mul_le_mul_right (b i) (show D ≤ 2*b (i-3) by omega)
  refine Nat.le_of_mul_le_mul_left (show D*b i ≤ D*(4*C*H) from ?_) (by omega)
  nlinarith only [hp,hl]

private theorem relax {A B R δ ε : ℕ} (h : δ*A ≤ δ*B+R) (he : ε ≤ δ) :
    ε*A ≤ ε*B+R := by
  rcases le_total A B with h'|h'
  · exact (Nat.mul_le_mul_left _ h').trans (Nat.le_add_right _ _)
  · have hm := Nat.mul_le_mul_right (A-B) he
    rw [Nat.mul_sub,Nat.mul_sub] at hm
    have hu := Nat.mul_le_mul_left ε h'
    have hv := Nat.mul_le_mul_left δ h'
    omega

theorem Record.product (r : Record b N D H E K C) (hi : Live N D H 1001 i)
    (ht : i+3 ≤ N) {w : ℕ} (hw : w ≤ 1000+E) :
    w*(D*H) ≤ w*(b i*b (i+3))+D*H ∧ w*(b i*b (i+3)) ≤ w*(D*H)+D*H := by
  have hs := r.size
  have hd := r.big
  have hh := r.spread
  have hC := r.cap.pos
  have hL := r.left
  have hR := r.right
  have ha := r.largeH
  have hb := r.largeD
  have hspan : H ≤ span D H := Nat.le_add_right _ _
  have hr := r.law.rel i (by unfold Live at hi;omega)
  have h0 := r.rough (i:=i) (by unfold Live at hi ⊢;omega)
  have h1 := r.rough (i:=i+1) (by unfold Live at hi ⊢;omega)
  have h2 := r.rough (i:=i+2) (by unfold Live at hi ⊢;omega)
  rw [Nat.mul_assoc 4] at h0 h1 h2
  have hx : H ≤ C*H := by simpa using Nat.mul_le_mul_right H hC
  constructor
  · have hl : D*H ≤ b i*b (i+3)+1001*span D H := by unfold Live at hi;omega
    have hu := Nat.mul_le_mul_left (1000+E) hl
    rw [Nat.mul_add] at hu
    exact relax (by omega) hw
  · have hu : b i*b (i+3) ≤ D*H+14*(C*H) := by omega
    have ht' := Nat.mul_le_mul_left (1000+E) hu
    rw [Nat.mul_add] at ht'
    have hm := Nat.mul_le_mul_right H hb
    apply relax _ hw
    nlinarith only [ht',hm]

theorem Record.give_fine (r : Record b N D H E K C) : Fine b N D H E := by
  have hd := r.big
  have hh := r.spread
  have hs := r.size
  have hw : H ≤ span D H := Nat.le_add_right _ _
  have values (j : ℕ) (hj : Live N D H 1000 j) : 99*D ≤ 100*b j ∧ 100*b j ≤ 101*H := by
    have hl := r.lower (i:=j) (by unfold Live at hj ⊢;omega)
    have h4 : 4 ≤ j := by unfold Live at hj;omega
    have hv := r.lower (i:=j-3) (by unfold Live at hj ⊢;omega)
    have hu := r.product (i:=j-3) (w:=1000) (by unfold Live at hj ⊢;omega)
      (by unfold Live at hj;omega) (by omega)
    rw [show j-3+3=j by omega] at hu
    refine ⟨by omega,?_⟩
    have he := Nat.mul_le_mul_right (b j) hv
    refine Nat.le_of_mul_le_mul_left (show D*(100*b j) ≤ D*(101*H) from ?_) (by omega)
    nlinarith only [he,hu.2,Nat.zero_le (D*H)]
  refine ⟨⟨r.law,hd,hh,r.power,by omega,r.head,values,?_⟩,
    r.digits,r.height,fun i => r.anchor,fun i hi ht => r.product (i:=i) (by unfold Live at hi ⊢;omega) ht (by omega)⟩
  intro i hi ht
  have hh' := r.product (i:=i) (by unfold Live at hi ⊢;omega) ht (w:=1000) (by omega)
  omega

def scale (C E T : ℕ) :=
  1073741824 + 10000*(1000+E) + 14*(1000+E)*C + E*E + T

def quadratic (C E T : ℕ) :=
  scale C E T + T*(scale C E T)^10

private theorem scale_le (hD : N < T*D^12) (hN : quadratic C E T*D^2 < N) :
    scale C E T ≤ D := by
  by_contra! h'
  have hu := Nat.mul_le_mul_right (D^2)
    (Nat.mul_le_mul_left T (Nat.pow_le_pow_left h'.le 10))
  rw [show T*D^10*D^2=T*D^12 by ring] at hu
  unfold quadratic at hN
  rw [Nat.add_mul] at hN
  omega

private theorem width {R : ℕ} (hD : 2*R ≤ D) (hH : 2*R*D ≤ H) :
    R*span D H ≤ D*H := by
  have ha := Nat.mul_le_mul_right H hD
  have hb := Nat.mul_le_mul_left D hH
  unfold span
  nlinarith only [ha,hb]

set_option maxRecDepth 4096 in
theorem make_record (h : Law b) (hc : Bound b C) (h0 : b N=D)
    (hmin : ∀ i, i < N → i ≤ quadratic C E T*(b i)^2)
    (hfail : quadratic C E T*D^2 < N) (hpow : N < T*D^12) :
    ∃ H, Record b N D H E (quadratic C E T) C ∧ E*E*D ≤ H := by
  have hL := scale_le hpow hfail
  let L := scale C E T
  have hd : 1073741824 ≤ D := by unfold scale at hL;omega
  have hp : 0 < D := by omega
  have hk : L ≤ quadratic C E T := Nat.le_add_right _ _
  let H := N/D
  have hg : quadratic C E T*D ≤ H := by
    refine (Nat.le_div_iff_mul_le hp).mpr ?_
    rw [Nat.mul_assoc,← sq]
    exact hfail.le
  have hlarge (r : ℕ) (hr : r ≤ L) : r*D ≤ H :=
    (Nat.mul_le_mul_right D (hr.trans hk)).trans hg
  have hLo : D*H ≤ N := Nat.mul_div_le N D
  have hHi : N < D*H+D := by
    rw [← Nat.mul_succ]
    exact Nat.lt_mul_div_succ N hp
  have hU : H ≤ D^12 := by
    have hu := Nat.mul_le_mul_right (D^12) (show T ≤ D by unfold scale at hL;omega)
    exact Nat.le_of_mul_le_mul_left (hLo.trans (hpow.le.trans hu)) hp
  have he : 10000*(1000+E) ≤ L := by unfold L scale;omega
  have hf : E*E*D ≤ H := hlarge _ (by unfold L scale;omega)
  have hw : 5000000*span D H ≤ N :=
    (width (show 2*5000000 ≤ D by change L ≤ D at hL;omega) (hlarge _ (by omega))).trans hLo
  have hw' : (1000+E)*(1001*span D H) ≤ D*H := by
    rw [← Nat.mul_assoc]
    exact width (by change L ≤ D at hL;omega) (hlarge _ (by omega))
  exact ⟨H,⟨h,hc,hd,hlarge _ (by omega),hU,hw,h0,hmin,hfail,hLo,hHi,
    by unfold scale at hL;omega,hw',by change L ≤ D at hL;omega,
    by change L ≤ D at hL;omega,hlarge _ (by omega)⟩,hf⟩




end A372983.Order
