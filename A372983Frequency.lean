import A372983Histogram

/-!
For every N at least 576, including incomplete square intervals, all
seven observed counts differ from N times their predicted masses by
at most (28000/288) times sqrt N. The constant here is deliberately loose.
-/

namespace A372983.Family

theorem tally_growth (f : ℕ → ℕ) (k u v : ℕ) (h : u ≤ v) :
    tally f k u ≤ tally f k v ∧ tally f k v ≤ tally f k u + (v-u) := by
  induction v,h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    rw [tally]
    split <;> omega

theorem tally_le (f : ℕ → ℕ) (k n : ℕ) : tally f k n ≤ n := by
  simpa only [tally, Nat.sub_zero, Nat.zero_add] using
    (tally_growth f k 0 n (Nat.zero_le n)).2

theorem intercept_bound {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (k : Fin 7) : intercept i k ≤ 1728 := by
  have ha := one_period hr hi 0 k
  have hb := (tally_growth f k (edge 0) (edge 1) (by decide)).2
  rw [show 0+1=1 by rfl,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at ha
  rw [ha,show edge 1-edge 0=1728 by decide] at hb
  omega

theorem bracket {n : ℕ} (hn : 576 ≤ n) :
    ∃ u : ℕ, edge u ≤ n ∧ n < edge (u+1) ∧ 24*(u+1) ≤ n.sqrt := by
  have hs : 24 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  let u := n.sqrt/24-1
  refine ⟨u,?_,?_,by unfold u; omega⟩
  · unfold edge cut
    exact Nat.le_sqrt'.mp (by unfold u; omega)
  · unfold edge cut
    by_contra! h
    have := Nat.le_sqrt'.mpr h
    unfold u at this
    omega

private theorem end_error (u s : ℕ) (h : 24*(u+1) ≤ s) :
    165888 + 497664*(u+1) ≤ 28000*s := by omega

theorem discrepancy {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (k : Fin 7) (n : ℕ) (hn : 576 ≤ n) :
    weight i k*n ≤ 288*tally f k (n+1) + 28000*n.sqrt ∧
    288*tally f k (n+1) ≤ weight i k*n + 28000*n.sqrt := by
  obtain ⟨u,hl,hu,hs⟩ := bracket hn
  have hb := intercept_bound hr hi k
  have hq := weight_bound i k
  have hc := tally_le f k 576
  constructor
  · have hh := quadratic hr hi u k
    have h0 := (tally_growth f k (edge u) (n+1) (by omega)).1
    have h1 : 2*u^2*weight i k ≤ tally f k (n+1) + 2*u*weight i k := by omega
    calc
      _ ≤ weight i k * edge (u+1) := Nat.mul_le_mul_left _ hu.le
      _ = 288*(2*u^2*weight i k) + (2304*u+2304)*weight i k := by
          rw [edge_eq]; ring
      _ ≤ 288*(tally f k (n+1) + 2*u*weight i k) + (2304*u+2304)*weight i k :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 288 h1) _
      _ = 288*tally f k (n+1) + (2880*u+2304)*weight i k := by ring
      _ ≤ 288*tally f k (n+1) + 28000*n.sqrt := by
          have := Nat.mul_le_mul_left (2880*u+2304) hq
          omega
  · have hh := quadratic hr hi (u+1) k
    have h0 := (tally_growth f k (n+1) (edge (u+1)) (by omega)).1
    have h1 := Nat.mul_le_mul_left (u+1) hb
    have h2 : tally f k (n+1) ≤ 576+(u+1)*1728+2*(u+1)^2*weight i k := by omega
    calc
      _ ≤ 288*(576+(u+1)*1728+2*(u+1)^2*weight i k) := Nat.mul_le_mul_left _ h2
      _ = weight i k*edge u + 165888 + 497664*(u+1) := by rw [edge_eq]; ring
      _ ≤ weight i k*n + 28000*n.sqrt := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hl) (end_error u n.sqrt hs)



end A372983.Family
