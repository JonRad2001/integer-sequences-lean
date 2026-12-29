import A372983OrderTriple

namespace A372983.Order

open A372983.General A372983.Direct

variable {b : ℕ → ℕ} {N D H M K x : ℕ}

private theorem pair_compare {a z A Z U W e : ℕ}
    (hd : a < A) (hp : a+z+e+5 ≤ W)
    (ha : a*U ≤ x+5+z+e+a) (hz : z*W ≤ x+6+e+U+z)
    (hZ : x+9 < W*Z) : a*(a+z) ≤ A*(A+Z) := by
  rw [Nat.mul_comm W Z] at hZ
  have hu : a*U ≤ Z*W + W := by omega
  have hv : z*W ≤ Z*W+U+W := by omega
  have hw : a*z ≤ A*Z + a+1 := by
    have hpos : 1 ≤ W := by omega
    refine Nat.le_of_mul_le_mul_right (show a*z*W ≤ (A*Z+a+1)*W from ?_) hpos
    calc
      _ = a*(z*W) := by ring
      _ ≤ a*(Z*W+U+W) := Nat.mul_le_mul_left _ hv
      _ = a*(Z*W)+a*U+a*W := by ring
      _ ≤ a*(Z*W)+(Z*W+W)+a*W :=
        Nat.add_le_add_right (Nat.add_le_add_left hu _) _
      _ = ((a+1)*Z+a+1)*W := by ring
      _ ≤ _ := Nat.mul_le_mul_right _
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _) _)
  have he := Nat.mul_le_mul (show a+1 ≤ A by omega) (show a+1 ≤ A by omega)
  nlinarith

theorem Arena.compare_partner (a : Arena b N D H)
    {i j : ℕ} (hi : Live N D H 1000 i) (hj : Live N D H 1000 j)
    (hi' : i+3 ≤ N) (hj' : j+3 ≤ N) (hm : 1 ≤ M)
    (hu : b (i+3) ≤ M*D) (hv : 16*M*D ≤ b (j+3)) : 4*b j ≤ b i := by
  have hh := a.large_partner hi hi' hu
  have hl := a.small_partner hj hj' (K:=8*M) (by rwa [← Nat.mul_assoc])
  refine Nat.le_of_mul_le_mul_left (show 2*M*(4*b j) ≤ 2*M*b i from ?_) (by omega)
  rw [show 2*M*(4*b j)=8*M*b j by ring]
  exact hl.trans hh

theorem Arena.pair_step (a : Arena b N D H) (hi : Live N D H 1000 x)
    (ht : x+11 ≤ N) (hm : 1 ≤ M) (hg : wide M*D ≤ H)
    (h9 : 16*M*D ≤ b (x+9)) (h10 : b (x+10) ≤ M*D) (h11 : b (x+11) ≤ M*D) :
    b (x+4) < b (x+10) ∧
    b (x+4)*(b (x+4)+b (x+5)) ≤ b (x+10)*(b (x+10)+b (x+11)) := by
  have hx := a.positive hi
  have hr := a.law
  have h4 : b (x+4) ≤ 2*(M*D) := a.earlier (i:=x+4)
    (by unfold Live at hi ⊢;omega) (by omega) h10
  have h5 : b (x+5) ≤ 2*(M*D) := a.earlier (i:=x+5)
    (by unfold Live at hi ⊢;omega) (by omega) h11
  have h6 : 4*b (x+6) ≤ b (x+8) := a.compare_partner (i:=x+8) (j:=x+6)
    (by unfold Live at hi ⊢;omega) (by unfold Live at hi ⊢;omega)
    (by omega) (by omega) hm h11 h9
  have h8 := a.high_room (x:=x+8) (by unfold Live at hi ⊢;omega) (by omega) hm hg h11
  have hm' : 1 ≤ M*D := Nat.mul_le_mul hm (show 1 ≤ D by have := a.big;omega)
  have hd : b (x+4) < b (x+10) := by
    apply stride_lt hr (x:=x+4) (by omega)
    change b (x+4)+b (x+5)+b (x+6) ≤ b (x+8)+b (x+9)
    omega
  have hz : x+9+b (x+9)+b (x+10) < b (x+8)*b (x+11) := (hr.rel (x+8) (by omega)).1
  exact ⟨hd,pair_compare hd (show b (x+4)+b (x+5)+b (x+6)+5 ≤ b (x+8) by omega)
    (hr.rel (x+4) (by omega)).2 (hr.rel (x+5) (by omega)).2
    (show x+9 < b (x+8)*b (x+11) by omega)⟩

def pairCap (K : ℕ) := 4*K*K+1

def pairNeed (K : ℕ) := wide (pairCap K)+tripleNeed (16*pairCap K)+10*K

private theorem exclude_pair_aux (a : Arena b N D H)
    (hg : wide (pairCap K)*D ≤ H) (h3 : tripleNeed (16*pairCap K)*D ≤ H)
    (k n : ℕ) (ht : n ≤ N) (hn : N+6*k ≤ n+700*span D H) (ho : b (n-1) ≤ k)
    (h1 : b (n-1)*(b (n-1)+b n) ≤ K*D*(K*D+K*D)) : False := by
  induction k generalizing n with
  | zero => have := a.law.pos (n-1);omega
  | succ k ih =>
    let x := n-11
    have hs := a.size
    have hp := a.span_pos
    have hd : 1 ≤ D := by have := a.big;omega
    have he : n=x+11 := by unfold x;omega
    have hi : Live N D H 1000 x := by unfold Live;omega
    have low := a.half (i:=n-1) (by unfold Live;omega)
    have hu : b (n-1)+b n ≤ pairCap K*D := by
      refine Nat.le_of_mul_le_mul_left
        (show D*(b (n-1)+b n) ≤ D*(pairCap K*D) from ?_) hd
      have hh := Nat.mul_le_mul_right (b (n-1)+b n) low
      unfold pairCap
      nlinarith only [hh,h1,Nat.zero_le (D^2)]
    have hv : 16*pairCap K*D ≤ b (n-2) := by
      by_contra! h'
      apply a.no_three (n:=n) (by unfold Live;omega) h3 h'.le
      · rw [Nat.mul_assoc];omega
      · rw [Nat.mul_assoc];omega
    rw [he,show x+11-1=x+10 by omega] at ho h1 hu
    rw [he,show x+11-2=x+9 by omega] at hv
    obtain ⟨hlt,h4⟩ := a.pair_step hi (by omega)
      (by unfold pairCap;omega) hg hv (by omega) (by omega)
    exact ih (x+5) (by omega) (by omega) (show b (x+4) ≤ k by omega) (h4.trans h1)

theorem Arena.no_pair (a : Arena b N D H) {n : ℕ} (ht : Live N D H 500 n)
    (hg : pairNeed K*D ≤ H) (h1 : b (n-1) ≤ K*D) (h2 : b n ≤ K*D) : False := by
  unfold pairNeed at hg
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 10] at hg
  have hh := a.span_high
  exact exclude_pair_aux a (K:=K) (by omega) (by omega) (K*D) n ht.1
    (by unfold Live at ht;omega) h1 (Nat.mul_le_mul h1 (Nat.add_le_add h1 h2))



end A372983.Order
