import A372983OrderPair
import A372983OrderApproach

/-!
Two bounded entries at distance two force a bounded third term in
the same parity. An isolated minimum cannot persist either.
-/

namespace A372983.Order

open A372983.General A372983.Direct

variable {b : ℕ → ℕ} {N D H E M K x n : ℕ}

def middle (K : ℕ) := amp K*K+1

def olderCap (K : ℕ) := amp K*(16*middle K)+16

def thirdNeed (K : ℕ) := wide (middle K)+10*K

private theorem distance_step (a : Arena b N D H) (hi : Live N D H 1000 x)
    (ht : x+11 ≤ N) (hm : 1 ≤ M) (hg : wide M*D ≤ H)
    (h7 : 16*M*D ≤ b (x+7)) (h9 : b (x+9) ≤ M*D) (h11 : b (x+11) ≤ M*D) :
    b (x+3) < b (x+9) := by
  have hx := a.positive hi
  have h3 : b (x+3) ≤ 2*(M*D) := a.earlier (i:=x+3)
    (by unfold Live at hi ⊢;omega) (by omega) h9
  have h5 : b (x+5) ≤ 2*(M*D) := a.earlier (i:=x+5)
    (by unfold Live at hi ⊢;omega) (by omega) h11
  have h4 : 4*b (x+4) ≤ b (x+8) := a.compare_partner (i:=x+8) (j:=x+4)
    (by unfold Live at hi ⊢;omega) (by unfold Live at hi ⊢;omega)
    (by omega) (by omega) hm h11 h7
  have h8 := a.high_room (x:=x+8) (by unfold Live at hi ⊢;omega) (by omega) hm hg h11
  apply stride_lt a.law (x:=x+3) (by omega)
  change b (x+3)+b (x+4)+b (x+5) ≤ b (x+7)+b (x+8)
  omega

theorem Arena.third (a : Arena b N D H) (ht : Live N D H 200 n)
    (hg : thirdNeed K*D ≤ H) (h0 : b n ≤ K*D) (h2 : b (n-2) ≤ K*D) :
    b (n-4) ≤ olderCap K*D := by
  by_contra! h'
  have hh := a.span_high
  have hs := a.size
  have hp := a.span_pos
  unfold thirdNeed at hg
  rw [Nat.add_mul,Nat.mul_assoc 10] at hg
  unfold Live at ht
  have hu : ∀ j, j ≤ K*D → b (n-2-6*j)+j ≤ b (n-2) := by
    intro j
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih =>
      intro hj
      have hv := ih (by omega)
      let x := n-6*j-11
      have h11 : x+11+6*j=n := by unfold x;omega
      have hi : Live N D H 1000 x := by unfold Live;omega
      have hm : 1 ≤ middle K := Nat.succ_pos _
      have h9 : b (x+9) ≤ middle K*D := by
        rw [show x+9=n-2-6*j by omega]
        have ha : 1 ≤ amp K := Nat.one_le_pow _ _ (by decide)
        have hk : K ≤ middle K := by
          have := Nat.mul_le_mul_right K ha
          unfold middle
          omega
        exact (show b (n-2-6*j) ≤ K*D by omega).trans (Nat.mul_le_mul_right _ hk)
      have h11' : b (x+11) ≤ middle K*D := by
        have hw := (a.walk (i:=x+11) (by unfold Live;omega) (n:=j)
          (K:=K) (by omega) (by omega)).2
        rw [h11] at hw
        refine hw.trans ((Nat.mul_le_mul_left _ h0).trans ?_)
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      have h7 : 16*middle K*D ≤ b (x+7) := by
        have hw := (a.walk (i:=x+7) (by unfold Live;omega) (n:=j)
          (K:=K) (by omega) (by omega)).1
        rw [show x+7+6*j=n-4 by omega] at hw
        have hb : amp K*(16*middle K*D) ≤ b (n-4) := by
          rw [← Nat.mul_assoc]
          exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans h'.le
        exact Nat.le_of_mul_le_mul_left (hb.trans hw) (Nat.one_le_pow _ _ (by decide))
      have hd := distance_step a hi (by omega) hm (by omega) h7 h9 h11'
      rw [show x+3=n-2-6*(j+1) by omega,show x+9=n-2-6*j by omega] at hd
      omega
  have := hu (K*D) le_rfl
  have := a.law.pos (n-2-6*(K*D))
  omega

private theorem isolated_step (a : Arena b N D H) (hi : Live N D H 1000 x)
    (ht : x+11 ≤ N)
    (h7 : 16*D ≤ b (x+7)) (h9 : 16*D ≤ b (x+9)) (h10 : 16*D ≤ b (x+10))
    (h11 : b (x+11) ≤ D) : b (x+5) ≤ D ∧ b (x+7) < b (x+1) := by
  have hx := a.positive hi
  have hd := a.big
  have hg : wide 1*D ≤ H := by simpa [wide] using a.spread
  have h11' : b (x+11) ≤ 1*D := by simpa using h11
  have h5 : b (x+5) ≤ D := by
    have hu := a.earlier (i:=x+5) (by unfold Live at hi ⊢;omega) (by omega) h11'
    have hw := a.high_room (x:=x+8) (by unfold Live at hi ⊢;omega)
      (by omega) le_rfl hg h11'
    have h6 : 4*b (x+6) ≤ b (x+8) := a.compare_partner (i:=x+8) (j:=x+6)
      (by unfold Live at hi ⊢;omega) (by unfold Live at hi ⊢;omega)
      (by omega) (by omega) le_rfl h11' h9
    have h7' : 4*b (x+7) ≤ b (x+8) := a.compare_partner (i:=x+8) (j:=x+7)
      (by unfold Live at hi ⊢;omega) (by unfold Live at hi ⊢;omega)
      (by omega) (by omega) le_rfl h11' h10
    apply le_trans _ h11
    apply stride_le a.law (x:=x+5) (by omega)
    change b (x+5)+b (x+6)+b (x+7) ≤ b (x+8)
    omega
  have h5' : b (x+5) ≤ 1*D := by simpa using h5
  have hw := a.high_room (x:=x+2) (by unfold Live at hi ⊢;omega)
    (by omega) le_rfl hg h5'
  have h4 : 4*b (x+4) ≤ b (x+2) := a.compare_partner (i:=x+2) (j:=x+4)
    (by unfold Live at hi ⊢;omega) (by unfold Live at hi ⊢;omega)
    (by omega) (by omega) le_rfl h5' h7
  have h6 : 4*b (x+6) ≤ b (x+2) := a.compare_partner (i:=x+2) (j:=x+6)
    (by unfold Live at hi ⊢;omega) (by unfold Live at hi ⊢;omega)
    (by omega) (by omega) le_rfl h5' h9
  have ha : x+2+b (x+2)+b (x+3) < b (x+1)*b (x+4) := (a.law.rel (x+1) (by omega)).1
  have hb : b (x+4)*b (x+7) ≤ x+5+b (x+5)+b (x+6)+b (x+4) :=
    (a.law.rel (x+4) (by omega)).2
  refine ⟨h5,?_⟩
  by_contra! h'
  have hm := Nat.mul_le_mul_right (b (x+4)) h'
  rw [Nat.mul_comm (b (x+7)) (b (x+4))] at hm
  omega

theorem Arena.together (a : Arena b N D H) (hk : 16 ≤ K)
    (hg : thirdNeed K*D ≤ H) (hp : pairNeed K*D ≤ H) :
    b (N-4) ≤ olderCap K*D := by
  by_contra! h'
  have hs := a.size
  have hw := a.span_high
  have hd := a.big
  have hh := a.spread
  have hK := Nat.mul_le_mul_right D hk
  have hK' := Nat.mul_le_mul_right D (show 16 ≤ olderCap K by unfold olderCap;omega)
  have hc : ∀ j, j ≤ 3*H →
      b (N-6*j) ≤ D ∧ b (N-4)+j ≤ b (N-6*j-4) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨a.head.le,le_rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨h0,h4⟩ := ih (by omega)
      let x := N-6*j-11
      have he : x+11=N-6*j := by unfold x;omega
      have hi : Live N D H 1000 x := by unfold Live x;omega
      have ht : x+11 ≤ N := by omega
      rw [← he] at h0 h4
      rw [show x+11-4=x+7 by omega] at h4
      have h9 : 16*D ≤ b (x+9) := by
        by_contra! hlow
        have hu := a.third (n:=x+11) (by unfold Live;omega) hg (by omega)
          (show b (x+9) ≤ K*D by omega)
        rw [show x+11-4=x+7 by omega] at hu
        omega
      have h10 : 16*D ≤ b (x+10) := by
        by_contra! hlow
        exact a.no_pair (n:=x+11) (by unfold Live;omega) hp
          (show b (x+10) ≤ K*D by omega) (by omega)
      obtain ⟨h5,h7⟩ := isolated_step a hi ht (by omega) h9 h10 h0
      rw [show N-6*(j+1)=x+5 by omega,show x+5-4=x+1 by omega]
      exact ⟨h5,by omega⟩
  have hu := (hc (3*H) le_rfl).2
  have hv := a.twice (i:=N-6*(3*H)-4) (by unfold Live;omega)
  omega

def finalCap (K : ℕ) := olderCap K+2*olderCap (olderCap K)+1

theorem Arena.full (a : Arena b N D H) (hk : 16 ≤ K)
    (hg : thirdNeed K*D ≤ H) (hp : pairNeed K*D ≤ H)
    (hu : thirdNeed (olderCap K)*D ≤ H) :
    b (N-4) ≤ finalCap K*D ∧ b (N-2) ≤ finalCap K*D := by
  have hs := a.size
  have hw := a.span_pos
  have hd := a.big
  have h4 := a.together hk hg hp
  have h6 : b (N-6) ≤ olderCap K*D := by
    have hh := a.earlier (i:=N-6) (K:=1) (by unfold Live;omega) (by omega)
      (by rw [show N-6+6=N by omega,a.head,Nat.one_mul])
    have hv := Nat.mul_le_mul_right D (show 2 ≤ olderCap K by unfold olderCap;omega)
    omega
  have h8 := a.third (n:=N-4) (by unfold Live;omega) hu h4 h6
  rw [show N-4-4=N-8 by omega] at h8
  have hz := (a.slow (i:=N-8) (by unfold Live;omega) (by omega)).2
  rw [show N-8+6=N-2 by omega] at hz
  have ht := Nat.mul_le_mul_right (b (N-8)) (show D+16 ≤ 2*D by omega)
  rw [show 2*D*b (N-8)=D*(2*b (N-8)) by ring] at ht
  have h2 := Nat.le_of_mul_le_mul_left (hz.trans ht) (by omega)
  unfold finalCap
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

def required (K : ℕ) :=
  thirdNeed K + pairNeed K + thirdNeed (olderCap K) + endCap (finalCap K)

theorem Fine.impossible (f : Fine b N D H E) (hk : 16 ≤ K) (hr : required K ≤ E)
    (hH : E*E*D ≤ H) : False := by
  unfold required at hr
  have h1 := (Nat.mul_le_mul_right D (show thirdNeed K ≤ E by omega)).trans f.height
  have h2 := (Nat.mul_le_mul_right D (show pairNeed K ≤ E by omega)).trans f.height
  have h3 := (Nat.mul_le_mul_right D (show thirdNeed (olderCap K) ≤ E by omega)).trans f.height
  obtain ⟨h4,h5⟩ := f.toArena.full hk h1 h2 h3
  exact f.no_full (K:=finalCap K) (by omega) hH (by unfold finalCap;omega) h4 h5



end A372983.Order
