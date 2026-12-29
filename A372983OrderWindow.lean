import A372983GeneralEnergy

/-!
Quantitative window conditions near an exceptionally small record.
A margin is a fixed multiple of H+D², counted from the final index N.
-/

namespace A372983.Order

open A372983.General

def span (D H : ℕ) := H+D*D

def Live (N D H k i : ℕ) : Prop := i ≤ N ∧ N ≤ i+k*span D H

structure Arena (b : ℕ → ℕ) (N D H : ℕ) : Prop where
  law : Law b
  big : 1073741824 ≤ D
  spread : 1000*D ≤ H
  power : H ≤ D^12
  size : 10000*span D H ≤ N
  head : b N=D
  values : ∀ i, Live N D H 1000 i → 99*D ≤ 100*b i ∧ 100*b i ≤ 101*H
  prod : ∀ i, Live N D H 1000 i → i+3 ≤ N →
    999*(D*H) ≤ 1000*(b i*b (i+3)) ∧ 1000*(b i*b (i+3)) ≤ 1001*(D*H)

structure Fine (b : ℕ → ℕ) (N D H E : ℕ) : Prop extends Arena b N D H where
  digits : E ≤ D
  height : E*D ≤ H
  record : ∀ i, i ≤ N → N ≤ i+E*D → D ≤ b i
  sharp : ∀ i, Live N D H 1000 i → i+3 ≤ N →
    E*(D*H) ≤ E*(b i*b (i+3))+D*H ∧ E*(b i*b (i+3)) ≤ E*(D*H)+D*H

variable {b : ℕ → ℕ} {N D H E k i j K L : ℕ}

theorem Arena.span_big (a : Arena b N D H) : 1000*D ≤ span D H :=
  a.spread.trans (Nat.le_add_right _ _)

theorem Arena.span_high (_a : Arena b N D H) : H ≤ span D H :=
  Nat.le_add_right _ _

theorem Arena.span_pos (a : Arena b N D H) : 1000 ≤ span D H := by
  have := a.span_big
  have := a.big
  omega

theorem Arena.positive (a : Arena b N D H) (hi : Live N D H 1000 i) : 1 ≤ i := by
  have := a.size
  have := a.span_pos
  unfold Live at hi
  omega

theorem Arena.between (a : Arena b N D H) (hi : Live N D H 1000 i) (hj : i+3 ≤ N) :
    D*H ≤ 2*(b i*b (i+3)) ∧ b i*b (i+3) ≤ 2*(D*H) := by
  have := a.prod i hi hj
  omega

theorem Arena.half (a : Arena b N D H) (hi : Live N D H 1000 i) : D ≤ 2*b i := by
  have := a.values i hi
  omega

theorem Arena.twice (a : Arena b N D H) (hi : Live N D H 1000 i) : b i ≤ 2*H := by
  have := a.values i hi
  omega

theorem Arena.large_partner (a : Arena b N D H) (hi : Live N D H 1000 i) (hj : i+3 ≤ N)
    (hu : b (i+3) ≤ K*D) : H ≤ 2*K*b i := by
  have hh := (a.between hi hj).1
  have hp := a.big
  refine Nat.le_of_mul_le_mul_left (show D*H ≤ D*(2*K*b i) from ?_) (by omega)
  calc
    _ ≤ 2*(b i*b (i+3)) := hh
    _ ≤ 2*(b i*(K*D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
    _ = _ := by ring

theorem Arena.small_partner (a : Arena b N D H) (hi : Live N D H 1000 i) (hj : i+3 ≤ N)
    (hu : 2*K*D ≤ b (i+3)) : K*b i ≤ H := by
  have hh := (a.between hi hj).2
  have hp := a.big
  refine Nat.le_of_mul_le_mul_left (show 2*D*(K*b i) ≤ 2*D*H from ?_) (by omega)
  calc
    _ = b i*(2*K*D) := by ring
    _ ≤ b i*b (i+3) := Nat.mul_le_mul_left _ hu
    _ ≤ _ := by rw [Nat.mul_assoc]; exact hh

private theorem slow_step {x y w : ℕ} (hw : 1 ≤ w)
    (hy : D*H ≤ 2*(y*w)) (hx : x*w ≤ y*w+8*H) : D*x ≤ (D+16)*y := by
  refine Nat.le_of_mul_le_mul_right (show D*x*w ≤ (D+16)*y*w from ?_) hw
  rw [Nat.mul_assoc]
  have hm := Nat.mul_le_mul_left D hx
  rw [Nat.mul_add,show D*(8*H)=8*(D*H) by ring] at hm
  rw [show (D+16)*y*w=D*(y*w)+16*(y*w) by ring]
  omega

theorem Arena.slow (a : Arena b N D H) (hi : Live N D H 1000 i) (hj : i+6 ≤ N) :
    D*b i ≤ (D+16)*b (i+6) ∧ D*b (i+6) ≤ (D+16)*b i := by
  have hp := a.positive hi
  have h0 := a.law.rel i hp
  have h3 : i+4+b (i+4)+b (i+5) < b (i+3)*b (i+6) ∧
      b (i+3)*b (i+6) ≤ i+4+b (i+4)+b (i+5)+b (i+3) :=
    a.law.rel (i+3) (by omega)
  have he := (a.between hi (by omega)).1
  have hf : D*H ≤ 2*(b (i+3)*b (i+6)) :=
    (a.between (i:=i+3) (by unfold Live at hi ⊢;omega) (by omega)).1
  have hb (j : ℕ) (hl : j ≤ 5) : b (i+j) ≤ 2*H :=
    a.twice (by unfold Live at hi ⊢;omega)
  have h1 := a.twice hi
  have hd := a.big
  have hh := a.spread
  rw [Nat.mul_comm (b (i+3)) (b (i+6))] at h3 hf
  constructor
  · apply slow_step (a.law.pos _) hf
    have := hb 1 (by decide)
    have := hb 2 (by decide)
    omega
  · apply slow_step (a.law.pos _) he
    have := hb 3 (by decide)
    have := hb 4 (by decide)
    have := hb 5 (by decide)
    omega

theorem Arena.earlier (a : Arena b N D H) (hi : Live N D H 1000 i) (hj : i+6 ≤ N)
    (hu : b (i+6) ≤ K*D) : b i ≤ 2*(K*D) := by
  have hh := (a.slow hi hj).1
  have hd := a.big
  have hm := Nat.mul_le_mul_right (b (i+6)) (show D+16 ≤ 2*D by omega)
  rw [show 2*D*b (i+6)=D*(2*b (i+6)) by ring] at hm
  exact (Nat.le_of_mul_le_mul_left (hh.trans hm) (by omega)).trans (Nat.mul_le_mul_left _ hu)

def amp (k : ℕ) := 2^(64*k)

private theorem short_chain (v : ℕ → ℕ) {n : ℕ} (hd : 64 ≤ D) (hn : 32*n ≤ D)
    (hs : ∀ j, j < n → D*v (j+1) ≤ (D+16)*v j) :
    v n ≤ 2*v 0 := by
  have he : ∀ j, j ≤ n → D*v j ≤ (D+32*j)*v 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have hl := hh.trans (Nat.mul_le_mul_right _ (show D+32*j ≤ D*2 by omega))
      rw [Nat.mul_assoc] at hl
      have hv := Nat.le_of_mul_le_mul_left hl (by omega)
      have hu := hs j hj
      rw [Nat.add_mul] at hu hh
      rw [show (D+32*(j+1))*v 0 = D*v 0+32*j*v 0+32*v 0 by ring]
      omega
  have hl := (he n le_rfl).trans (Nat.mul_le_mul_right _ (show D+32*n ≤ D*2 by omega))
  rw [Nat.mul_assoc] at hl
  exact Nat.le_of_mul_le_mul_left hl (by omega)

private theorem chain (v : ℕ → ℕ) (n r : ℕ) (hd : 64 ≤ D) (hn : n ≤ r*(D/32))
    (hs : ∀ j, j < n → D*v (j+1) ≤ (D+16)*v j) : v n ≤ 2^r*v 0 := by
  induction r generalizing n with
  | zero => rw [show n=0 by omega];simp
  | succ r ih =>
    rw [Nat.add_mul,Nat.one_mul] at hn
    let j := n-D/32
    have hj : j ≤ n := Nat.sub_le _ _
    have hl := ih j (by unfold j;omega) (fun i hi => hs i (by omega))
    have hu := short_chain (fun i => v (j+i)) (n:=n-j) hd (by unfold j;omega)
      (fun i hi => hs (j+i) (by omega))
    rw [show j+(n-j)=n by omega,Nat.add_zero] at hu
    exact hu.trans (by rw [pow_succ',Nat.mul_assoc];exact Nat.mul_le_mul_left _ hl)

private theorem chain_d (v : ℕ → ℕ) (n : ℕ) (hd : 64 ≤ D) (hn : n ≤ K*D)
    (hs : ∀ j, j < n → D*v (j+1) ≤ (D+16)*v j) : v n ≤ amp K*v 0 := by
  apply chain _ _ _ hd _ hs
  have hu := Nat.mul_le_mul_left K (show D ≤ 64*(D/32) by omega)
  rw [show 64*K*(D/32)=K*(64*(D/32)) by ring]
  exact hn.trans hu

theorem Arena.walk (a : Arena b N D H) (hi : Live N D H 1000 i) {n : ℕ}
    (hn : n ≤ K*D) (he : i+6*n ≤ N) :
    b (i+6*n) ≤ amp K*b i ∧ b i ≤ amp K*b (i+6*n) := by
  have hd : 64 ≤ D := by have := a.big; omega
  have hs (j : ℕ) (hj : j<n) := a.slow (i:=i+6*j)
    (by unfold Live at hi ⊢;omega) (by omega)
  constructor
  · apply chain_d (fun j => b (i+6*j)) n hd hn
    intro j hj
    rw [show i+6*(j+1)=i+6*j+6 by omega]
    exact (hs j hj).2
  · have hh := chain_d (fun j => b (i+6*(n-j))) n hd hn (fun j hj => by
      have hu := (hs (n-(j+1)) (by omega)).1
      rwa [show i+6*(n-(j+1))+6=i+6*(n-j) by omega] at hu)
    simpa using hh

end A372983.Order
