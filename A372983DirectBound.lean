import A372983GeneralEnergy

/-!
Quantitative alternative proof for arbitrary nonnegative starts.
After the linear upper bound only elementary integer inequalities are
needed to obtain an explicit escape time for any bounded interval.
-/

namespace A372983.Direct

open A372983.General
open Filter Set
open scoped Topology

variable {b : ℕ → ℕ} {C Q : ℕ}

/-- The two neighboring division inequalities imply a parity-wise
ceiling invariant. Indices are translated by two to avoid subtraction. -/
theorem parity_bound (h : Law b) (t : ℕ)
    (hu : b (t+2) ≤ Q*(b (t+1)+1)*(b (t+3)+1)) :
    b (t+4) ≤ Q*(b (t+3)+1)*(b (t+5)+1) := by
  have ha := (h.rel (t+1) (by omega)).2
  have hb := (h.rel (t+2) (by omega)).1
  change b (t+1)*b (t+4) ≤ t+2+b (t+2)+b (t+3)+b (t+1) at ha
  change t+3+b (t+3)+b (t+4) < b (t+2)*b (t+5) at hb
  have he : (b (t+1)+1)*b (t+4) < (b (t+5)+1)*b (t+2)+(b (t+1)+1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm (b (t+5))]
    omega
  by_contra! hh
  have hl := Nat.mul_le_mul_left (b (t+1)+1)
    (show Q*(b (t+3)+1)*(b (t+5)+1)+1 ≤ b (t+4) by omega)
  have hr := Nat.mul_le_mul_left (b (t+5)+1) hu
  have hc : (b (t+1)+1)*(Q*(b (t+3)+1)*(b (t+5)+1)+1) =
      (b (t+5)+1)*(Q*(b (t+1)+1)*(b (t+3)+1))+(b (t+1)+1) := by ring
  omega

def quot (b : ℕ → ℕ) (i : ℕ) : ℕ :=
  (b (i+2)-1)/((b (i+1)+1)*(b (i+3)+1))+1

theorem quot_iff (h : Law b) (i : ℕ) :
    quot b i ≤ Q ↔ b (i+2) ≤ Q*(b (i+1)+1)*(b (i+3)+1) := by
  have hp := h.pos (i+2)
  unfold quot
  rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul (by positivity),← Nat.mul_assoc]
  omega

theorem quot_step (h : Law b) (i : ℕ) : quot b (i+2) ≤ quot b i :=
  (quot_iff h (i+2)).mpr (parity_bound h i ((quot_iff h i).mp le_rfl))

def initialCap (b : ℕ → ℕ) := max (quot b 0) (quot b 1)

theorem quot_le (h : Law b) (i : ℕ) : quot b i ≤ initialCap b := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact le_max_left _ _
    | 1 => exact le_max_right _ _
    | j+2 => exact (quot_step h j).trans (ih j (by omega))

theorem middle_bound (h : Law b) (i R : ℕ) (hl : b (i+1) ≤ R) (hr : b (i+3) ≤ R) :
    b (i+2) ≤ initialCap b * (R+1) * (R+1) :=
  ((quot_iff h i).mp (quot_le h i)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) (Nat.succ_le_succ hr))

structure Bound (b : ℕ → ℕ) (C : ℕ) : Prop where
  pos : 1 ≤ C
  val : ∀ i, b i ≤ C*(i+1)
  prod : ∀ x j, 1 ≤ x → j ≤ 8 → b (x+j)*b (x+j+3) ≤ C*x

def initialEnergy (b : ℕ → ℕ) := 8*(3+b 1+b 2+b 3)+b 0

def initialBound (b : ℕ → ℕ) := 36*(initialEnergy b+1)

theorem first_energy (h : Law b) : E b 1 + 8 ≤ (initialEnergy b:ℝ) := by
  have ha (j : ℕ) : 1+1/(b j:ℝ) ≤ 2 := by
    have hp : (1:ℝ) ≤ b j := by exact_mod_cast h.pos j
    have hu : 1/(b j:ℝ) ≤ 1 :=
      (div_le_iff₀ (by linarith : 0 < (b j:ℝ))).mpr (by linarith)
    linarith
  let L : ℝ := 2+(b 1:ℝ)+(b 2:ℝ)+(b 3:ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have hb : E b 1 ≤ L * 2 * 2 * 2 := by
    have hu : E b 1 = L*(1+1/(b 1:ℝ))*(1+1/(b 2:ℝ))*(1+1/(b 3:ℝ)) := by
      unfold E L
      norm_num
    rw [hu]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ha 1) hl) (ha 2)
      (by positivity) (by positivity)) (ha 3) (by positivity) (by positivity)
  unfold initialEnergy
  push_cast
  unfold L at hb
  linarith [Nat.cast_nonneg (α:=ℝ) (b 0)]

theorem val_bound (h : Law b) (i : ℕ) : b i ≤ initialEnergy b*(i+1) := by
  by_cases hi : i=0
  · rw [hi]
    unfold initialEnergy
    omega
  have hu := energy_bound h i (by omega)
  have hv := first_energy h
  have hl := energy_lower b i
  have hm : (8:ℝ) ≤ (initialEnergy b:ℝ) := by
    have := (Nat.cast_nonneg (α:=ℝ) (b 1)).trans (energy_lower b 1)
    linarith
  have he : (b i:ℝ) ≤ (initialEnergy b:ℝ)*(i+1) := by
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) i)]
  exact_mod_cast he

theorem bound (h : Law b) : Bound b (initialBound b) := by
  refine ⟨by unfold initialBound;omega,fun i => (val_bound h i).trans
    (Nat.mul_le_mul_right _ (by unfold initialBound; omega)),?_⟩
  intro x j hx hj
  have hv (r : ℕ) (hr : r ≤ x+10) : b r ≤ initialEnergy b*(12*x) :=
    (val_bound h r).trans (Nat.mul_le_mul_left _ (by omega))
  have hu := (h.rel (x+j) (by omega)).2
  have h0 := hv (x+j) (by omega)
  have h1 := hv (x+j+1) (by omega)
  have h2 := hv (x+j+2) (by omega)
  have he : initialBound b*x = 36*x+3*(initialEnergy b*(12*x)) := by
    unfold initialBound
    ring
  omega




end A372983.Direct
