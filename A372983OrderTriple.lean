import A372983OrderWindow
import A372983DirectBlock

/-!
The weighted triple argument with an auxiliary scale chosen locally.
-/

namespace A372983.Order

open A372983.General A372983.Direct

variable {b : ℕ → ℕ} {N D H M K S x : ℕ}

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

private theorem weighted {a A z Z U V : ℕ} (hd : a < A) (h0 : 1 ≤ S)
    (hs : 2*a ≤ S) (hx : x < Z*V)
    (hu : S*(a*U) ≤ (S+1)*x) (hz : z*V ≤ Z*V+(A-a+1)*U) :
    a*a*z ≤ A*A*Z := by
  have hc := prefactor hd hs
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
    (hd : a < A) (ha : S*(a*U) ≤ (S+1)*x) (hs : S=2*a) (h0 : 1 ≤ a)
    (_hp : d+z ≤ U) (hq : a+d+2*z ≤ W)
    (hU : a*U ≤ x+4+d+z+a) (hV : d*V ≤ x+5+z+U+d)
    (hW : z*W ≤ x+6+U+V+z)
    (hA : x+7+V+W < U*A) (hB : x+8+W+A < V*B)
    (hZ : x+9+A+B < W*Z)
    : a*a*d ≤ A*A*B ∧ a*a*z ≤ A*A*Z := by
  rw [Nat.mul_comm U A] at hA
  rw [Nat.mul_comm V B] at hB
  rw [Nat.mul_comm W Z] at hZ
  have he : (A-a+1)*U+a*U=A*U+U := by
    rw [← Nat.add_mul,show A-a+1+a=A+1 by omega,Nat.add_mul,Nat.one_mul]
  have hl := Nat.mul_le_mul_right U (show 2 ≤ A-a+1 by omega)
  have hd' : d*V ≤ B*V+(A-a+1)*U := by omega
  have hz' : z*W ≤ Z*W+(A-a+1)*U := by omega

  exact ⟨weighted hd (by omega) hs.ge (show x < B*V by omega) ha hd',
    weighted hd (by omega) hs.ge (show x < Z*W by omega) ha hz'⟩

theorem Arena.envelope (a : Arena b N D H) (hi : Live N D H 1000 x) (ht : x+3 ≤ N) :
    D*H ≤ 4*x := by
  have hh := a.span_high
  have hs := a.size
  have hp := a.positive hi
  have h0 := a.twice hi
  have h1 := a.twice (i:=x+1) (by unfold Live at hi ⊢;omega)
  have h2 := a.twice (i:=x+2) (by unfold Live at hi ⊢;omega)
  have hu := (a.law.rel x hp).2
  have hv := (a.between hi ht).1
  unfold Live at hi
  omega

def wide (M : ℕ) := 1000*M*M

theorem Arena.high_room (a : Arena b N D H) (hi : Live N D H 1000 x) (ht : x+3 ≤ N)
    (hm : 1 ≤ M) (hg : wide M*D ≤ H) (h0 : b (x+3) ≤ M*D) :
    100*(M*D) ≤ b x := by
  have hh := a.large_partner hi ht h0
  refine Nat.le_of_mul_le_mul_left (show 2*M*(100*(M*D)) ≤ 2*M*b x from ?_) (by omega)
  unfold wide at hg
  nlinarith only [hh,hg,Nat.zero_le (M*M*D)]

theorem Arena.local_step (a : Arena b N D H) (hi : Live N D H 1000 x)
    (ht : x+11 ≤ N) (hm : 1 ≤ M) (hg : wide M*D ≤ H)
    (h9 : b (x+9) ≤ M*D) (h10 : b (x+10) ≤ M*D) (h11 : b (x+11) ≤ M*D) :
    b (x+3) < b (x+9) ∧
    b (x+3)*b (x+3)*b (x+4) ≤ b (x+9)*b (x+9)*b (x+10) ∧
    b (x+3)*b (x+3)*b (x+5) ≤ b (x+9)*b (x+9)*b (x+11) := by
  have hx := a.positive hi
  have hr := a.law
  have h3 : b (x+3) ≤ 2*(M*D) := a.earlier (i:=x+3) (by unfold Live at hi ⊢;omega) (by omega) h9
  have h4 := a.earlier (i:=x+4) (by unfold Live at hi ⊢;omega) (by omega) h10
  have h5 := a.earlier (i:=x+5) (by unfold Live at hi ⊢;omega) (by omega) h11
  have h6 := a.high_room (x:=x+6) (by unfold Live at hi ⊢;omega) (by omega) hm hg h9
  have h8 := a.high_room (x:=x+8) (by unfold Live at hi ⊢;omega) (by omega) hm hg h11
  have hd : b (x+3) < b (x+9) := by
    apply stride_lt hr (x:=x+3) (by omega)
    change b (x+3)+b (x+4)+b (x+5) ≤ b (x+7)+b (x+8)
    omega
  have hm' : 1 ≤ M*D := Nat.mul_le_mul hm (show 1 ≤ D by have := a.big;omega)
  have hb : 40*(M*D)*(M*D) ≤ x := by
    have hu := Nat.mul_le_mul_left D hg
    have hv := a.envelope hi (by omega)
    unfold wide at hu
    nlinarith only [hu,hv,Nat.zero_le (M*D*(M*D))]
  let s := 2*b (x+3)
  have ha : s*(b (x+3)*b (x+6)) ≤ (s+1)*x := by
    have hp : b (x+3)*b (x+6) ≤ x+4+b (x+4)+b (x+5)+b (x+3) :=
      (hr.rel (x+3) (by omega)).2
    have hq := Nat.mul_le_mul_left s
      (show b (x+3)*b (x+6) ≤ x+10*(M*D) by omega)
    rw [Nat.mul_add] at hq
    have hw := Nat.mul_le_mul_right (10*(M*D)) (show s ≤ 4*(M*D) by unfold s;omega)
    nlinarith only [hq,hw,hb]
  exact ⟨hd,triple_compare hd ha rfl (hr.pos _)
    (show b (x+4)+b (x+5) ≤ b (x+6) by omega)
    (show b (x+3)+b (x+4)+2*b (x+5) ≤ b (x+8) by omega)
    (hr.rel (x+3) (by omega)).2 (hr.rel (x+4) (by omega)).2 (hr.rel (x+5) (by omega)).2
    (hr.rel (x+6) (by omega)).1 (hr.rel (x+7) (by omega)).1 (hr.rel (x+8) (by omega)).1⟩

def tripleCap (K : ℕ) := 4*(K*K*K+1)

def tripleNeed (K : ℕ) := wide (tripleCap K)+10*K

private theorem project {u v : ℕ} (hd : 1 ≤ D) (hu : D ≤ 2*u) (hv : D ≤ 2*v)
    (ht : u*u*v ≤ (K*D)^3) : u ≤ tripleCap K*D ∧ v ≤ tripleCap K*D := by
  have hh : 4*(u*u*v) ≤ tripleCap K*D*(D*D) := by
    have := Nat.mul_le_mul_left 4 ht
    unfold tripleCap
    nlinarith only [this,Nat.zero_le (D^3)]
  constructor
  · have h1 := Nat.mul_le_mul_left u (Nat.mul_le_mul hu hv)
    rw [show u*(2*u*(2*v))=4*(u*u*v) by ring] at h1
    exact Nat.le_of_mul_le_mul_right (h1.trans hh) (by positivity)
  · have h2 := Nat.mul_le_mul_left v (Nat.mul_le_mul hu hu)
    rw [show v*(2*u*(2*u))=4*(u*u*v) by ring] at h2
    exact Nat.le_of_mul_le_mul_right (h2.trans hh) (by positivity)

private theorem exclude_aux (a : Arena b N D H) (hg : wide (tripleCap K)*D ≤ H)
    (k n : ℕ) (ht : n ≤ N) (hn : N+6*k ≤ n+900*span D H) (ho : b (n-2) ≤ k)
    (h1 : b (n-2)*b (n-2)*b (n-1) ≤ (K*D)^3)
    (h2 : b (n-2)*b (n-2)*b n ≤ (K*D)^3) : False := by
  induction k generalizing n with
  | zero => have := a.law.pos (n-2);omega
  | succ k ih =>
    let x := n-11
    have hs := a.size
    have hp := a.span_pos
    have hd : 1 ≤ D := by have := a.big;omega
    have he : n=x+11 := by unfold x;omega
    have hi : Live N D H 1000 x := by unfold Live;omega
    rw [he,show x+11-2=x+9 by omega] at ho h1 h2
    rw [show x+11-1=x+10 by omega] at h1
    have low (j : ℕ) (hj : j ≤ 11) : D ≤ 2*b (x+j) :=
      a.half (by unfold Live;omega)
    obtain ⟨h9,h10⟩ := project hd (low 9 (by decide)) (low 10 (by decide)) h1
    have h11 := (project hd (low 9 (by decide)) (low 11 (by decide)) h2).2
    obtain ⟨hlt,h4,h5⟩ := a.local_step hi (by omega)
      (by unfold tripleCap; omega) hg h9 h10 h11
    exact ih (x+5) (by omega) (by omega) (show b (x+3) ≤ k by omega)
      (h4.trans h1) (h5.trans h2)

theorem Arena.no_three (a : Arena b N D H) {n : ℕ} (ht : Live N D H 800 n)
    (hg : tripleNeed K*D ≤ H)
    (h1 : b (n-2) ≤ K*D) (h2 : b (n-1) ≤ K*D) (h3 : b n ≤ K*D) : False := by
  unfold tripleNeed at hg
  rw [Nat.add_mul,Nat.mul_assoc 10] at hg
  have hh := a.span_high
  apply exclude_aux a (K:=K) (by omega) (K*D) n ht.1
    (by unfold Live at ht;omega) h1
  · rw [pow_succ,sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
  · rw [pow_succ,sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h3



end A372983.Order
