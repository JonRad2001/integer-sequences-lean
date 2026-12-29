import A372983Lattice

/-!
Formale Fassung von Abschnitt 6, dritter Teil: Summe ueber 24 Zeilen, dann ueber alle Abschnitte.
-/

namespace A372983.Distribution
open A372983 A372983.Family

theorem partSum_le {g : ℕ → ℕ} {b : ℕ} (h : ∀ r, g r ≤ b) (n : ℕ) : partSum g n ≤ b*n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [partSum, Nat.mul_succ]; exact Nat.add_le_add ih (h n)

/-- Treffer in den ersten und zweiten Sechserbloecken von sechs Grundzeilen. -/
def sa (i : Fin 8) (k : ℕ) : ℕ := partSum (fun r => za i r k) 6
def sb (i : Fin 8) (k : ℕ) : ℕ := partSum (fun r => zb i r k) 6

theorem sa_le (i : Fin 8) (k : ℕ) : sa i k ≤ 36 := partSum_le (fun _ => counts_le _ _ _ _ _) 6
theorem sb_le (i : Fin 8) (k : ℕ) : sb i k ≤ 36 := partSum_le (fun _ => counts_le _ _ _ _ _) 6

/-- Die Zahlen A_h und B_h des Papiers mit h = k-2. -/
def gA (i : Fin 8) (k : ℕ) : ℕ := sa i k + sa (turn i) k + sa (turn (turn i)) k + sa (turn (turn (turn i))) k
def gB (i : Fin 8) (k : ℕ) : ℕ := sb i k + sb (turn i) k + sb (turn (turn i)) k + sb (turn (turn (turn i))) k

theorem sechs_teil {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} {j : ℕ} (hi : Here f j i)
    (k : ℕ) (t : ℝ) (r : ℕ) (hu : r ≤ 6) :
    |6*((teil f t k ((24+r+6*j)^2) : ℝ) - teil f t k (cut j)) -
      (24+6*j)*((partSum (fun a => za i a k) r : ℕ)*c1 k t +
        (partSum (fun a => zb i a k) r : ℕ)*c2 k t)| ≤ 1300*r := by
  induction r with
  | zero => simp [partSum, cut]
  | succ r ih =>
    have h := ih (by omega)
    have z := zeile hr hi (show r < 6 by omega) (m:=24+r+6*j) rfl k t
    rw [show 24+r+6*j+1 = 24+(r+1)+6*j by omega] at z
    have a6 : (za i r k:ℝ) ≤ 6 := by exact_mod_cast counts_le _ _ _ _ _
    have b6 : (zb i r k:ℝ) ≤ 6 := by exact_mod_cast counts_le _ _ _ _ _
    have a0 : (0:ℝ) ≤ za i r k := Nat.cast_nonneg _
    have b0 : (0:ℝ) ≤ zb i r k := Nat.cast_nonneg _
    obtain ⟨u0,u1⟩ : 0 ≤ c1 k t ∧ c1 k t ≤ 1 := klemm_rand _
    obtain ⟨w0,w1⟩ : 0 ≤ c2 k t ∧ c2 k t ≤ 1 := klemm_rand _
    have q0 : 0 ≤ za i r k*c1 k t + zb i r k*c2 k t := by positivity
    have q1 : za i r k*c1 k t + zb i r k*c2 k t ≤ 12 := by
      have := mul_le_mul a6 u1 u0 (by norm_num)
      have := mul_le_mul b6 w1 w0 (by norm_num)
      linarith
    have hr5 : (r:ℝ) ≤ 5 := by exact_mod_cast (show r ≤ 5 by omega)
    have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    have e0 : 0 ≤ (r:ℝ)*(za i r k*c1 k t + zb i r k*c2 k t) := mul_nonneg hr0 q0
    have e1 : (r:ℝ)*(za i r k*c1 k t + zb i r k*c2 k t) ≤ 5*12 :=
      mul_le_mul hr5 q1 q0 (by norm_num)
    rw [abs_le] at h z ⊢
    simp only [partSum]
    push_cast at z ⊢
    constructor <;> linarith

theorem sechs {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} {j : ℕ} (hi : Here f j i) (k : ℕ) (t : ℝ) :
    |6*((teil f t k (cut (j+1)) : ℝ) - teil f t k (cut j)) -
      (24+6*j)*(sa i k*c1 k t + sb i k*c2 k t)| ≤ 7800 := by
  have h := sechs_teil hr hi k t 6 le_rfl
  rw [show (24+6+6*j)^2 = cut (j+1) by unfold cut; ring] at h
  norm_num at h
  exact h

/-- Das 288-Fache des Beitrags der Abweichung k-2 zur Grenzverteilungsfunktion. -/
noncomputable def gew (i : Fin 8) (k : ℕ) (t : ℝ) : ℝ := gA i k*c1 k t + gB i k*c2 k t

theorem gew_rand (i : Fin 8) (k : ℕ) (t : ℝ) : 0 ≤ gew i k t ∧ gew i k t ≤ 288 := by
  obtain ⟨u0,u1⟩ : 0 ≤ c1 k t ∧ c1 k t ≤ 1 := klemm_rand _
  obtain ⟨w0,w1⟩ : 0 ≤ c2 k t ∧ c2 k t ≤ 1 := klemm_rand _
  have a : gA i k ≤ 144 := by
    have := sa_le i k; have := sa_le (turn i) k; have := sa_le (turn (turn i)) k
    have := sa_le (turn (turn (turn i))) k; unfold gA; omega
  have b : gB i k ≤ 144 := by
    have := sb_le i k; have := sb_le (turn i) k; have := sb_le (turn (turn i)) k
    have := sb_le (turn (turn (turn i))) k; unfold gB; omega
  have a' : (gA i k:ℝ) ≤ 144 := by exact_mod_cast a
  have b' : (gB i k:ℝ) ≤ 144 := by exact_mod_cast b
  unfold gew
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul a' u1 u0 (by norm_num)
  have := mul_le_mul b' w1 w0 (by norm_num)
  linarith

theorem abschnitt {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (u : ℕ) (k : ℕ) (t : ℝ) :
    |288*((teil f t k (edge (u+1)) : ℝ) - teil f t k (edge u)) -
      ((edge (u+1):ℝ) - edge u)*gew i k t| ≤ 1787904 := by
  have ha := orbit_all hr hi (4*u)
  rw [orbit_full] at ha
  have hb := (six_rows hr ha).1
  have hc := (six_rows hr hb).1
  have hd := (six_rows hr hc).1
  have h0 := sechs hr ha k t
  have h1 := sechs hr hb k t
  have h2 := sechs hr hc k t
  have h3 := sechs hr hd k t
  rw [show 4*u+1+1+1+1 = 4*(u+1) by omega] at h3
  obtain ⟨u0,u1⟩ : 0 ≤ c1 k t ∧ c1 k t ≤ 1 := klemm_rand _
  obtain ⟨w0,w1⟩ : 0 ≤ c2 k t ∧ c2 k t ≤ 1 := klemm_rand _
  have q (l : Fin 8) : 0 ≤ sa l k*c1 k t + sb l k*c2 k t ∧
      sa l k*c1 k t + sb l k*c2 k t ≤ 72 := by
    have a' : (sa l k:ℝ) ≤ 36 := by exact_mod_cast sa_le l k
    have b' : (sb l k:ℝ) ≤ 36 := by exact_mod_cast sb_le l k
    refine ⟨by positivity, ?_⟩
    have := mul_le_mul a' u1 u0 (by norm_num)
    have := mul_le_mul b' w1 w0 (by norm_num)
    linarith
  have q1 := q (turn i)
  have q2 := q (turn (turn i))
  have q3 := q (turn (turn (turn i)))
  have g := gew_rand i k t
  have ge : gew i k t = (sa i k*c1 k t + sb i k*c2 k t) +
      (sa (turn i) k*c1 k t + sb (turn i) k*c2 k t) +
      (sa (turn (turn i)) k*c1 k t + sb (turn (turn i)) k*c2 k t) +
      (sa (turn (turn (turn i))) k*c1 k t + sb (turn (turn (turn i))) k*c2 k t) := by
    unfold gew gA gB
    push_cast
    ring
  have e : ((edge (u+1):ℝ) - edge u) = 48*(24+24*u)+576 := by
    rw [edge_eq, edge_eq]
    push_cast
    ring
  rw [e]
  change |288*((teil f t k (cut (4*(u+1))) : ℝ) - teil f t k (cut (4*u))) - _| ≤ _
  generalize sa i k*c1 k t + sb i k*c2 k t = s0 at *
  generalize sa (turn i) k*c1 k t + sb (turn i) k*c2 k t = s1 at *
  generalize sa (turn (turn i)) k*c1 k t + sb (turn (turn i)) k*c2 k t = s2 at *
  generalize sa (turn (turn (turn i))) k*c1 k t + sb (turn (turn (turn i))) k*c2 k t = s3 at *
  rw [abs_le] at h0 h1 h2 h3 ⊢
  push_cast at h0 h1 h2 h3
  rw [ge] at g ⊢
  constructor <;> linarith

theorem teil_wachstum (f : ℕ → ℕ) (t : ℝ) (k u v : ℕ) (h : u ≤ v) :
    teil f t k u ≤ teil f t k v ∧ teil f t k v ≤ teil f t k u + (v-u) := by
  induction v,h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    rw [teil]
    split <;> omega

theorem am_rand {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (k : ℕ) (t : ℝ) (u : ℕ) :
    |288*(teil f t k (edge u) : ℝ) - edge u*gew i k t| ≤ 1787904*u + 165888 := by
  obtain ⟨g0,g1⟩ := gew_rand i k t
  induction u with
  | zero =>
    have h := (teil_wachstum f t k 0 576 (by omega)).2
    rw [teil] at h
    have h' : (teil f t k 576:ℝ) ≤ 576 := by exact_mod_cast (show teil f t k 576 ≤ 576 by omega)
    have h0 : (0:ℝ) ≤ teil f t k 576 := Nat.cast_nonneg _
    rw [show edge 0 = 576 by decide, abs_le]
    push_cast
    constructor <;> linarith
  | succ u ih =>
    have h := abschnitt hr hi u k t
    rw [abs_le] at h ih ⊢
    push_cast
    constructor <;> linarith

theorem ueberall {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (k : ℕ) (t : ℝ) {n : ℕ} (hn : 576 ≤ n) :
    |288*(teil f t k (n+1) : ℝ) - n*gew i k t| ≤ 93504*n.sqrt := by
  obtain ⟨u,hl,hu,hs⟩ := bracket hn
  obtain ⟨g0,g1⟩ := gew_rand i k t
  have h := am_rand hr hi k t u
  obtain ⟨w0,w1⟩ := teil_wachstum f t k (edge u) (n+1) (by omega)
  have e : edge (u+1) = edge u + 1152*u + 1728 := by rw [edge_eq, edge_eq]; ring
  have w0' : (teil f t k (edge u):ℝ) ≤ teil f t k (n+1) := by exact_mod_cast w0
  have w1' : (teil f t k (n+1):ℝ) ≤ teil f t k (edge u) + (1152*u+1728) := by
    exact_mod_cast (show teil f t k (n+1) ≤ teil f t k (edge u) + (1152*u+1728) by omega)
  have hl' : (edge u:ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n:ℝ) ≤ edge u + (1152*u+1728) := by
    exact_mod_cast (show n ≤ edge u + (1152*u+1728) by omega)
  have hs' : 24*((u:ℝ)+1) ≤ n.sqrt := by exact_mod_cast hs
  have r0 : 0 ≤ ((n:ℝ)-edge u)*gew i k t := mul_nonneg (by linarith) g0
  have r1 : ((n:ℝ)-edge u)*gew i k t ≤ (1152*u+1728)*288 :=
    mul_le_mul (by linarith) g1 g0 (by positivity)
  have u0 : (0:ℝ) ≤ u := Nat.cast_nonneg u
  rw [abs_le] at h ⊢
  constructor <;> linarith



end A372983.Distribution
