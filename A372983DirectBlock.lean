import A372983DirectBound

/-!
Elementary comparisons on a window starting at x. The last index
used is x+11. C bounds the products and D bounds a selected term.
-/

namespace A372983.Direct

open A372983.General

variable {b : ℕ → ℕ} {C D x : ℕ}

def cutoff (C D : ℕ) := 4*(C*D+3)

def start (C D : ℕ) := 12+D*cutoff C D

theorem cutoff_ge (hp : 1 ≤ C) (D : ℕ) : D ≤ cutoff C D := by
  have hh := Nat.mul_le_mul_right D hp
  unfold cutoff
  omega

theorem prior_big (h : Law b) (hx : 1 ≤ x) (j : ℕ)
    (hu : b (x+j+3) ≤ D) : x < b (x+j)*D := by
  have he := (h.rel (x+j) (by omega)).1
  have hl := Nat.mul_le_mul_left (b (x+j)) hu
  omega

theorem prior_high {a : ℕ} (ht : start C D ≤ x+11) (ha : x < a*D) :
    cutoff C D < a := by
  by_contra! h'
  have := Nat.mul_le_mul_right D h'
  rw [Nat.mul_comm (cutoff C D) D] at this
  unfold start at ht
  omega

theorem prior_small (h : Law b) (hc : Bound b C) (hx : 1 ≤ x)
    (j : ℕ) (hj : j ≤ 8) (hu : b (x+j+6) ≤ D) : b (x+j) ≤ C*D := by
  have hl : x < b (x+j+3)*D := prior_big h hx (j+3) hu
  have hv := (hc.prod x j hx hj).trans (Nat.mul_le_mul_left C hl.le)
  have he : C*(b (x+j+3)*D) = C*D*b (x+j+3) := by ring
  rw [he] at hv
  exact Nat.le_of_mul_le_mul_right hv (h.pos _)

theorem compare_small (hc : Bound b C) (hx : 1 ≤ x) (hd : 1 ≤ D)
    {a : ℕ} (ha : x < a*D) (j : ℕ) (hj : j ≤ 8)
    (hu : cutoff C D ≤ b (x+j+3)) : 4*b (x+j) ≤ a := by
  have hl : 4*(C*D) ≤ b (x+j+3) := by unfold cutoff at hu; omega
  have hv := (Nat.mul_le_mul_left (b (x+j)) hl).trans
    ((hc.prod x j hx hj).trans (Nat.mul_le_mul_left C ha.le))
  have he : 4*b (x+j)*(C*D) ≤ a*(C*D) := by
    calc
      _ = b (x+j)*(4*(C*D)) := by ring
      _ ≤ C*(a*D) := hv
      _ = _ := by ring
  have hp := hc.pos
  exact Nat.le_of_mul_le_mul_right he (by positivity)

theorem stride_lt (h : Law b) (hx : 1 ≤ x)
    (hs : b x+b (x+1)+b (x+2) ≤ b (x+4)+b (x+5)) : b x < b (x+6) := by
  have ha := (h.rel x hx).2
  have hb : x+4+b (x+4)+b (x+5) < b (x+3)*b (x+6) := (h.rel (x+3) (by omega)).1
  by_contra! h'
  have := Nat.mul_le_mul_left (b (x+3)) h'
  rw [Nat.mul_comm (b (x+3)) (b x)] at this
  omega

theorem stride_le (h : Law b) (hx : 1 ≤ x)
    (hs : b x+b (x+1)+b (x+2) ≤ b (x+3)) : b x ≤ b (x+6) := by
  have ha := (h.rel x hx).2
  have hb : x+4+b (x+4)+b (x+5) < b (x+3)*b (x+6) := (h.rel (x+3) (by omega)).1
  by_contra! h'
  have := Nat.mul_le_mul_right (b (x+3)) (show b (x+6)+1 ≤ b x by omega)
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_comm (b (x+6)) (b (x+3))] at this
  omega

theorem stride_reverse (h : Law b) (hx : 1 ≤ x)
    (hs : b (x+3)+b (x+4)+b (x+5)+3 ≤ b (x+2)) : b (x+6) < b x := by
  have ha := (h.rel x hx).1
  have hb : b (x+3)*b (x+6) ≤ x+4+b (x+4)+b (x+5)+b (x+3) :=
    (h.rel (x+3) (by omega)).2
  by_contra! h'
  have := Nat.mul_le_mul_left (b (x+3)) h'
  rw [Nat.mul_comm (b (x+3)) (b x)] at this
  omega

theorem three_drop (h : Law b) (hc : Bound b C) (ht : start C D ≤ x+11)
    (h9 : b (x+9) ≤ D) (h10 : b (x+10) ≤ D) (h11 : b (x+11) ≤ D) :
    b (x+3) < b (x+9) := by
  have hx : 1 ≤ x := by unfold start at ht;omega
  have h8 : cutoff C D < b (x+8) := prior_high ht (prior_big h hx 8 h11)
  have h3 := prior_small h hc hx 3 (by decide) h9
  have h4 := prior_small h hc hx 4 (by decide) h10
  have h5 := prior_small h hc hx 5 (by decide) h11
  unfold cutoff at h8
  apply stride_lt h (x:=x+3) (by omega)
  change b (x+3)+b (x+4)+b (x+5) ≤ b (x+7)+b (x+8)
  omega

theorem two_drop (h : Law b) (hc : Bound b C) (ht : start C D ≤ x+11)
    (h9 : cutoff C D ≤ b (x+9)) (h10 : b (x+10) ≤ D) (h11 : b (x+11) ≤ D) :
    b (x+4) < b (x+10) := by
  have hx : 1 ≤ x := by unfold start at ht;omega
  have h8 := prior_big h hx 8 h11
  have hh : cutoff C D < b (x+8) := prior_high ht h8
  have h4 := prior_small h hc hx 4 (by decide) h10
  have h5 := prior_small h hc hx 5 (by decide) h11
  have h6 := compare_small hc hx ((h.pos _).trans h11) h8 6 (by decide) h9
  unfold cutoff at hh
  apply stride_lt h (x:=x+4) (by omega)
  change b (x+4)+b (x+5)+b (x+6) ≤ b (x+8)+b (x+9)
  omega

end A372983.Direct
