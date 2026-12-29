import A372983DirectBlock

/-!
Product weights replace the repeated inflation of the crude bounds
in the direct argument. This yields explicit polynomial escape times.
-/

namespace A372983.Power

open A372983.General A372983.Direct

variable {b : ℕ → ℕ} {C S x : ℕ}

private theorem prefactor {a A S : ℕ} (h : a < A) (hs : 2*a ≤ S) :
    a*a*S + a*(A-a+1)*(S+1) ≤ A*A*S := by
  let r := A-a
  have hr : 1 ≤ r := by unfold r; omega
  have he : a+r=A := by unfold r; omega
  have h1 : 2*a*r ≤ r*r*S := by
    calc
      _ ≤ S*r := Nat.mul_le_mul_right _ hs
      _ = 1*r*S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
  calc
    _ ≤ a*a*S + a*(2*r)*(S+1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (show A-a+1 ≤ 2*r by unfold r;omega))) _
    _ = a*a*S + 2*a*r*S + 2*a*r := by ring
    _ ≤ a*a*S + 2*a*r*S + r*r*S := Nat.add_le_add_left h1 _
    _ = (a+r)*(a+r)*S := by ring
    _ = _ := by rw [he]

private theorem weighted {a A z Z U V : ℕ} (hd : a < A) (hp : 1 ≤ Z)
    (ht : A*A*Z ≤ S) (hx : x < Z*V)
    (hu : S*(a*U) ≤ (S+1)*x) (hz : z*V ≤ Z*V+(A-a+1)*U) :
    a*a*z ≤ A*A*Z := by
  have ha := Nat.mul_le_mul (show a+1 ≤ A by omega) (show a+1 ≤ A by omega)
  have he : A*A ≤ S := (show A*A ≤ A*A*Z by
    simpa using Nat.mul_le_mul_left (A*A) hp).trans ht
  have hs : 2*a ≤ S := by nlinarith
  have hc := prefactor hd hs
  have h0 : 1 ≤ S := by nlinarith
  have h1 : 1 ≤ V := by by_contra! h'; rw [show V=0 by omega,mul_zero] at hx; omega
  refine Nat.le_of_mul_le_mul_right (show a*a*z*(S*V) ≤ A*A*Z*(S*V) from ?_) (by positivity)
  calc
    a*a*z*(S*V) = a*a*S*(z*V) := by ring
    _ ≤ a*a*S*(Z*V+(A-a+1)*U) := Nat.mul_le_mul_left _ hz
    _ = a*a*S*(Z*V)+a*(A-a+1)*(S*(a*U)) := by ring
    _ ≤ a*a*S*(Z*V)+a*(A-a+1)*((S+1)*(Z*V)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _ hx.le))) _
    _ = (a*a*S + a*(A-a+1)*(S+1))*(Z*V) := by ring
    _ ≤ A*A*S*(Z*V) := Nat.mul_le_mul_right _ hc
    _ = A*A*Z*(S*V) := by ring

private theorem triple_compare {a B A Z d z U V W : ℕ}
    (hd : a < A) (hn : S*cutoff C S ≤ x)
    (hu : a ≤ C*S) (hv : d ≤ C*S) (hw : z ≤ C*S)
    (hp : cutoff C S < U) (hq : cutoff C S < W)
    (hU : a*U ≤ x+4+d+z+a) (hV : d*V ≤ x+5+z+U+d)
    (hW : z*W ≤ x+6+U+V+z)
    (hA : x+7+V+W < U*A) (hB : x+8+W+A < V*B)
    (hZ : x+9+A+B < W*Z)
    (hB' : 1 ≤ B) (hZ' : 1 ≤ Z) (h1 : A*A*B ≤ S) (h2 : A*A*Z ≤ S) :
    a*a*d ≤ S ∧ a*a*z ≤ S := by
  have ha : S*(a*U) ≤ (S+1)*x := by
    have hh : a*U ≤ x + cutoff C S := by unfold cutoff; omega
    have hh' := Nat.mul_le_mul_left S hh
    rw [Nat.mul_add] at hh'
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.mul_comm U A] at hA
  rw [Nat.mul_comm V B] at hB
  rw [Nat.mul_comm W Z] at hZ
  have he : (A-a+1)*U+a*U=A*U+U := by
    rw [← Nat.add_mul,show A-a+1+a=A+1 by omega,Nat.add_mul,Nat.one_mul]
  have hl := Nat.mul_le_mul_right U (show 2 ≤ A-a+1 by omega)
  unfold cutoff at hp hq
  have hd' : d*V ≤ B*V+(A-a+1)*U := by omega
  have hz' : z*W ≤ Z*W+(A-a+1)*U := by omega
  exact ⟨(weighted hd hB' h1 (show x < B*V by omega) ha hd').trans h1,
    (weighted hd hZ' h2 (show x < Z*W by omega) ha hz').trans h2⟩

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

theorem factors {A B Z : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : A*A*B ≤ S) (h2 : A*A*Z ≤ S) : A ≤ S ∧ B ≤ S ∧ Z ≤ S := by
  have ha : 1 ≤ A*A := Nat.mul_le_mul hA hA
  have hb : A*A ≤ S := (show A*A ≤ A*A*B by simpa using Nat.mul_le_mul_left (A*A) hB).trans h1
  have hx : A ≤ A*A := by simpa using Nat.mul_le_mul_left A hA
  exact ⟨hx.trans hb,(show B ≤ A*A*B by simpa using Nat.mul_le_mul_right B ha).trans h1,
    (show Z ≤ A*A*Z by simpa using Nat.mul_le_mul_right Z ha).trans h2⟩

theorem triple_weight (h : Law b) (hc : Bound b C) (ht : start C S ≤ x+11)
    (h1 : b (x+9)*b (x+9)*b (x+10) ≤ S)
    (h2 : b (x+9)*b (x+9)*b (x+11) ≤ S) :
    b (x+3)<b (x+9) ∧ b (x+3)*b (x+3)*b (x+4) ≤ S ∧
      b (x+3)*b (x+3)*b (x+5) ≤ S := by
  have hx : 1 ≤ x := by unfold start at ht;omega
  have hn : S*cutoff C S ≤ x := by unfold start at ht;omega
  obtain ⟨h9,h10,h11⟩ := factors (h.pos _) (h.pos _) h1 h2
  have hd := three_drop h hc ht h9 h10 h11
  have hu := prior_small h hc hx 3 (by decide) h9
  have hv := prior_small h hc hx 4 (by decide) h10
  have hw := prior_small h hc hx 5 (by decide) h11
  have hp := prior_high ht (prior_big h hx 6 h9)
  have hq := prior_high ht (prior_big h hx 8 h11)
  exact ⟨hd,triple_compare hd hn hu hv hw hp hq
    (h.rel (x+3) (by omega)).2 (h.rel (x+4) (by omega)).2 (h.rel (x+5) (by omega)).2
    (h.rel (x+6) (by omega)).1 (h.rel (x+7) (by omega)).1 (h.rel (x+8) (by omega)).1
    (h.pos _) (h.pos _) h1 h2⟩

theorem pair_weight (h : Law b) (hc : Bound b C) (ht : start C S ≤ x+11)
    (h9 : cutoff C S ≤ b (x+9)) (h1 : b (x+10)*(b (x+10)+b (x+11)) ≤ S) :
    b (x+4)<b (x+10) ∧ b (x+4)*(b (x+4)+b (x+5)) ≤ S := by
  have hx : 1 ≤ x := by unfold start at ht;omega
  have hh : b (x+10)+b (x+11) ≤ S := by
    have := Nat.mul_le_mul_right (b (x+10)+b (x+11)) (h.pos (x+10))
    omega
  have h10 : b (x+10) ≤ S := by omega
  have h11 : b (x+11) ≤ S := by omega
  have hd := two_drop h hc ht h9 h10 h11
  have h8 := prior_big h hx 8 h11
  have hh' := prior_high ht h8
  have h4 := prior_small h hc hx 4 (by decide) h10
  have h5 := prior_small h hc hx 5 (by decide) h11
  have h6 := compare_small hc hx ((h.pos _).trans h11) h8 6 (by decide) h9
  have hp : b (x+4)+b (x+5)+b (x+6)+5 ≤ b (x+8) := by
    unfold cutoff at hh'
    omega
  have hZ : x+9+b (x+9)+b (x+10) < b (x+8)*b (x+11) := (h.rel (x+8) (by omega)).1
  exact ⟨hd,(pair_compare hd hp (h.rel (x+4) (by omega)).2
    (h.rel (x+5) (by omega)).2 (show x+9 < b (x+8)*b (x+11) by omega)).trans h1⟩




end A372983.Power
