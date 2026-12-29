import A372983GeneralLimits

/-!
The varying-parameter third-order Lyness energy and its increment.
For the autonomous real map compare Cima, Gasull and Mañosa, section 1.2,
https://arxiv.org/pdf/math/0612407#page=5 .
-/

namespace A372983.General

open Filter Set
open scoped Topology

/-- Only the integer division inequalities for b(n)=f(n)+1 are needed. -/
structure Law (b : ℕ → ℕ) : Prop where
  pos : ∀ i, 1 ≤ b i
  rel : ∀ i, 1 ≤ i →
      i+1+b (i+1)+b (i+2) < b i * b (i+3) ∧
      b i * b (i+3) ≤ i+1+b (i+1)+b (i+2)+b i

def plusOne (f : ℕ → ℕ) (i : ℕ) := f i + 1

theorem law_of_rec {f : ℕ → ℕ} (hr : Family.Rec f) : Law (plusOne f) := by
  refine ⟨fun _ => Nat.succ_pos _,fun i hi => ?_⟩
  have he : f (i+3) = (f (i+2)+f (i+1)+(i+3))/(f i+1) := hr _ (by omega)
  let A := f (i+2)+f (i+1)+(i+3)
  let D := f i+1
  have h1 : A < D*(A/D+1) := Nat.lt_mul_div_succ A (by unfold D; omega)
  have h2 : A/D*D ≤ A := Nat.div_mul_le_self A D
  unfold plusOne
  rw [he]
  change i+1+(f (i+1)+1)+(f (i+2)+1) < D*(A/D+1) ∧
    D*(A/D+1) ≤ i+1+(f (i+1)+1)+(f (i+2)+1)+(f i+1)
  have ha : i+1+(f (i+1)+1)+(f (i+2)+1)=A := by unfold A; omega
  rw [ha]
  refine ⟨h1,?_⟩
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm D]
  exact Nat.add_le_add_right h2 D

noncomputable def E (b : ℕ → ℕ) (i : ℕ) : ℝ :=
  (i+1+(b i:ℝ)+(b (i+1):ℝ)+(b (i+2):ℝ)) *
  (1+1/(b i:ℝ))*(1+1/(b (i+1):ℝ))*(1+1/(b (i+2):ℝ))

private theorem factor_bound (z : ℝ) (hz : 1 ≤ z) : 1+1/z ≤ 2 := by
  have : 1/z ≤ 1 := (div_le_iff₀ (by linarith : 0<z)).mpr (by linarith)
  linarith

private theorem local_increment (x w Q : ℝ) (hx : 1 ≤ x) (hw : 1 ≤ w)
    (hl : Q ≤ x*w) (hu : x*w ≤ Q+x) :
    (Q+1+w)*(1+1/w) - (Q+x)*(1+1/x) ≤ 2 := by
  have hx' : 0 < x := by linarith
  have hw' : 0 < w := by linarith
  have id : (Q+1+w)*(1+1/w) - (Q+x)*(1+1/x) =
      1+1/w + ((x*w-Q)*(w-x))/(x*w) := by
    field_simp
    ring
  rw [id]
  rcases le_total w x with h | h
  · have h' : (x*w-Q)*(w-x)/(x*w) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)
    linarith [factor_bound w hw]
  · have h' : (x*w-Q)*(w-x)/(x*w) ≤ (w-x)/w := by
      rw [div_le_div_iff₀ (by positivity) hw']
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show x*w-Q ≤ x by linarith)
          (show 0 ≤ w-x by linarith)) hw'.le]
    have h'' : 1/w + (w-x)/w ≤ 1 := by
      rw [← add_div,div_le_iff₀ hw']
      linarith
    linarith

theorem energy_step {b : ℕ → ℕ} (h : Law b) (i : ℕ) (hi : 1 ≤ i) :
    E b (i+1) ≤ E b i + 8 := by
  let x : ℝ := b i
  let y : ℝ := b (i+1)
  let z : ℝ := b (i+2)
  let w : ℝ := b (i+3)
  let Q : ℝ := (i:ℝ)+1+y+z
  have hx : 1 ≤ x := by unfold x; exact_mod_cast h.pos i
  have hy : 1 ≤ y := by unfold y; exact_mod_cast h.pos (i+1)
  have hz : 1 ≤ z := by unfold z; exact_mod_cast h.pos (i+2)
  have hw : 1 ≤ w := by unfold w; exact_mod_cast h.pos (i+3)
  obtain ⟨hl,hu⟩ := h.rel i hi
  have hl' : Q ≤ x*w := by unfold Q x y z w; exact_mod_cast hl.le
  have hu' : x*w ≤ Q+x := by unfold Q x y z w; exact_mod_cast hu
  let q := (1+1/y)*(1+1/z)
  have hq : 0 ≤ q := by
    have hy' : 0 < y := by linarith
    have hz' : 0 < z := by linarith
    unfold q
    positivity
  have hqu : q ≤ 2*2 := by
    have hz' : 0<z := by linarith
    exact mul_le_mul (factor_bound y hy) (factor_bound z hz) (by positivity) (by norm_num)
  have hinc := mul_le_mul_of_nonneg_right (local_increment x w Q hx hw hl' hu') hq
  have he : E b (i+1)-E b i =
      ((Q+1+w)*(1+1/w) - (Q+x)*(1+1/x))*q := by
    unfold E
    push_cast
    change ((i:ℝ)+1+1+y+z+w)*(1+1/y)*(1+1/z)*(1+1/w) -
      ((i:ℝ)+1+x+y+z)*(1+1/x)*(1+1/y)*(1+1/z) = _
    unfold q Q
    ring
  linarith

theorem energy_bound {b : ℕ → ℕ} (h : Law b) (i : ℕ) (hi : 1 ≤ i) :
    E b i ≤ E b 1 + 8*(i:ℝ) := by
  induction i,hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    push_cast
    linarith [energy_step h i hi]

theorem energy_lower (b : ℕ → ℕ) (i : ℕ) : (b i:ℝ) ≤ E b i := by
  unfold E
  have h (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) : x ≤ x*(1+1/z) := by
    have := mul_nonneg hx (show 0 ≤ 1/z by positivity)
    linarith
  calc
    _ ≤ (i:ℝ)+1+(b i:ℝ)+(b (i+1):ℝ)+(b (i+2):ℝ) := by
      linarith [Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) (b (i+1)),
        Nat.cast_nonneg (α:=ℝ) (b (i+2))]
    _ ≤ _ := (h _ (b i:ℝ) (by positivity) (by positivity)).trans
      ((h _ (b (i+1):ℝ) (by positivity) (by positivity)).trans
        (h _ (b (i+2):ℝ) (by positivity) (by positivity)))

noncomputable def ratio (b : ℕ → ℕ) (n : ℕ) : ℝ := (b n:ℝ)/n

theorem bounded_window {b : ℕ → ℕ} (h : Law b) :
    ∃ C : ℝ, ∀ n i : ℕ, (b (n-i):ℝ)/(n:ℝ) ∈ Icc (0:ℝ) C := by
  have hE : 0 ≤ E b 1 := (Nat.cast_nonneg _).trans (energy_lower b 1)
  let C := (b 0:ℝ)+E b 1+8
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,fun n i => ⟨by positivity,?_⟩⟩
  by_cases hn : n=0
  · simp only [hn,Nat.cast_zero,div_zero]
    exact hC
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [div_le_iff₀ (by linarith : 0<(n:ℝ))]
  by_cases hi : n-i=0
  · rw [hi]
    have hc : (b 0:ℝ) ≤ C := by unfold C; linarith
    exact hc.trans (le_mul_of_one_le_right hC hp)
  · have hb := (energy_lower b (n-i)).trans (energy_bound h _ (by omega))
    have hj : ((n-i:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
    have h' := le_mul_of_one_le_right
      (show 0 ≤ (b 0:ℝ)+E b 1 by positivity) hp
    unfold C
    linarith [Nat.cast_nonneg (α:=ℝ) (b 0)]




end A372983.General
