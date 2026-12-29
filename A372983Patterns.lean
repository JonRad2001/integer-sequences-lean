import A372983Counts
import A372983Extended

/-!
Formale Fassung von Abschnitt 6, erster Teil: Zaehlung bis zu jeder Stelle
innerhalb einer Zeile, nicht nur an den Zeilenenden.
-/

namespace A372983.Distribution
open A372983 A372983.Family

theorem wieder {m t p d : ℕ} {s : State} (hm : 2 ≤ m) (hp : p ≠ 3)
    (hc : check m p (p+1) s 6 t s = true)
    (hlim : t+p*d+(6+d) ≤ 2*(m+d)+1) : ∀ r : ℕ, 6*r ≤ d →
    Trace ((m+d)^2+(t+p*d)) (6+6*r) (s.shift d) (s.shift d)
      (fun k => (1+r)*counts m 6 t s k) := by
  intro r
  induction r with
  | zero =>
    intro _
    have h := lift_trace (d:=d) (h:=p*d) hm (Or.inl hp) le_rfl (by nlinarith) hc (by omega)
    simpa using h
  | succ r ih =>
    intro hr
    have head := ih (by omega)
    have tail := lift_trace (d:=d) (h:=p*d+6*(r+1)) hm (Or.inl hp) (by omega)
      (by rw [Nat.add_mul, Nat.one_mul]; omega) hc (by omega)
    rw [show (m+d)^2+(t+(p*d+6*(r+1))) = (m+d)^2+(t+p*d)+(6+6*r) by omega] at tail
    rw [show 6+6*(r+1) = 6+6*r+6 by omega]
    exact (head.join tail).relabel ⟨rfl,rfl,rfl,le_rfl⟩ (fun j => by ring)

/-- Treffer im ersten und im zweiten Sechserblock der Grundzeile 24+r. -/
def za (i : Fin 8) (r k : ℕ) : ℕ := counts (24+r) 6 6 (tile i r).left k
def zb (i : Fin 8) (r k : ℕ) : ℕ := counts (24+r) 6 (24+r+6) (tile i r).right k

theorem counts_le (m l t : ℕ) (s : State) (k : ℕ) : counts m l t s k ≤ l := by
  induction l generalizing t s with
  | zero => exact le_rfl
  | succ l ih =>
    have := ih (t+1) (s.feed (value (m^2+t) s))
    simp only [counts]
    split <;> omega

theorem gitter {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} {j : ℕ} (hi : Here f j i)
    {r : ℕ} (hu : r < 6) {m : ℕ} (hm : m = 24+r+6*j) :
    (∀ v, v < 2*m+1 → Safe f (m^2+v)) ∧ ∀ k,
    (∀ s, s ≤ j+1 → tally f k (m^2+(6+6*s)) = tally f k (m^2+6) + s*za i r k) ∧
    (∀ s, s ≤ j+1 → tally f k (m^2+(m+6+6*s)) = tally f k (m^2+(m+6)) + s*zb i r k) := by
  obtain ⟨h0,_⟩ := step_rows hr hi r hu.le
  have hall := (full_row i r hu j f hr h0).2.1
  have hc : certified i r = true := certified_all i ⟨r,hu⟩
  simp only [certified, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,he⟩,hf⟩ := hc
  have h2 : 2 ≤ 24+r := by omega
  have r1 := lift_trace (d:=6*j) (h:=0) h2 (Or.inl (by decide)) (by omega) (by omega) ha (by omega)
  have r2 := wieder (d:=6*j) h2 (by decide) hb (by omega)
  have r3 := lift_trace (d:=6*j) (h:=6*j) h2 (Or.inl (by decide)) (by omega) (by omega) hc (by omega)
  have r4 := wieder (d:=6*j) h2 (by decide) he (by omega)
  rw [← hm] at h0 hall r1 r2 r3 r4
  have s1 : Attached f (m^2+(6+0*(6*j))) ((tile i r).left.shift (6*j)) := by
    have := (r1 f hr h0).1
    rwa [show m^2+(0+0)+6 = m^2+(6+0*(6*j)) by omega] at this
  have s2 : Attached f (m^2+(12+6*j)) ((tile i r).left.shift (6*j)) := by
    have := (r2 j le_rfl f hr s1).1
    rwa [show m^2+(6+0*(6*j))+(6+6*j) = m^2+(12+6*j) by omega] at this
  have s3 : Attached f (m^2+(24+r+6+1*(6*j))) ((tile i r).right.shift (6*j)) := by
    have := (r3 f hr s2).1
    rwa [show m^2+(12+6*j)+(24+r-6) = m^2+(24+r+6+1*(6*j)) by omega] at this
  refine ⟨fun v hv => hall _ (by omega) (by omega), fun k => ⟨?_,?_⟩⟩
  · intro s hs
    rcases s with _ | s
    · simp
    · have := (r2 s (by omega) f hr s1).2.2 k
      rw [show m^2+(6+0*(6*j))+(6+6*s) = m^2+(6+6*(s+1)) by omega,
        show m^2+(6+0*(6*j)) = m^2+6 by omega] at this
      rw [this, za, Nat.add_comm 1 s]
  · intro s hs
    rcases s with _ | s
    · simp
    · have := (r4 s (by omega) f hr s3).2.2 k
      rw [show m^2+(24+r+6+1*(6*j))+(6+6*s) = m^2+(m+6+6*(s+1)) by omega,
        show m^2+(24+r+6+1*(6*j)) = m^2+(m+6) by omega] at this
      rw [this, zb, Nat.add_comm 1 s]

/-- Innerhalb der Zeile waechst jede Zaehlung stueckweise linear, Fehler hoechstens 100. -/
theorem linear {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} {j : ℕ} (hi : Here f j i)
    {r : ℕ} (hu : r < 6) {m : ℕ} (hm : m = 24+r+6*j) (k v : ℕ) (hv : v ≤ 2*m+1) :
    6*tally f k (m^2+v) ≤ 6*tally f k (m^2) + za i r k*min v m + zb i r k*(v-m) + 600 ∧
    6*tally f k (m^2) + za i r k*min v m + zb i r k*(v-m) ≤ 6*tally f k (m^2+v) + 600 := by
  obtain ⟨g1,g2⟩ := (gitter hr hi hu hm).2 k
  have a6 : za i r k ≤ 6 := counts_le _ _ _ _ _
  have b6 : zb i r k ≤ 6 := counts_le _ _ _ _ _
  generalize za i r k = A at *
  generalize zb i r k = B at *
  have lip (u w : ℕ) (h : u ≤ w) := tally_growth f k (m^2+u) (m^2+w) (by omega)
  have erst : ∀ v ≤ m, 6*tally f k (m^2+v) ≤ 6*tally f k (m^2) + A*v + 276 ∧
      6*tally f k (m^2) + A*v ≤ 6*tally f k (m^2+v) + 276 := by
    intro v hv
    have l0 := lip 0 v (by omega)
    rw [Nat.add_zero] at l0
    by_cases h6 : v < 6
    · have : A*v ≤ 6*6 := Nat.mul_le_mul a6 h6.le
      omega
    · obtain ⟨s,e,hs,he,he'⟩ : ∃ s e, s ≤ j+1 ∧ v = 6+6*s+e ∧ e ≤ 17 :=
        ⟨min (j+1) ((v-6)/6), v-6-6*min (j+1) ((v-6)/6), by omega, by omega, by omega⟩
      have g := g1 s hs
      have l1 := lip 0 6 (by omega)
      have l2 := lip (6+6*s) v (by omega)
      rw [Nat.add_zero] at l1
      have m1 : A*e ≤ 6*17 := Nat.mul_le_mul a6 he'
      have m2 : A*v = 6*A + 6*(s*A) + A*e := by rw [he]; ring
      omega
  by_cases h : v ≤ m
  · have := erst v h
    rw [min_eq_left h, show v-m = 0 by omega, Nat.mul_zero]
    omega
  · have h0 := erst m le_rfl
    rw [min_eq_right (by omega)]
    obtain ⟨w,rfl⟩ : ∃ w, v = m+w := ⟨v-m, by omega⟩
    rw [show m+w-m = w by omega]
    by_cases h6 : w < 6
    · have : B*w ≤ 6*6 := Nat.mul_le_mul b6 h6.le
      have := lip m (m+w) (by omega)
      omega
    · obtain ⟨s,e,hs,he,he'⟩ : ∃ s e, s ≤ j+1 ∧ w = 6+6*s+e ∧ e ≤ 18 :=
        ⟨min (j+1) ((w-6)/6), w-6-6*min (j+1) ((w-6)/6), by omega, by omega, by omega⟩
      have g := g2 s hs
      have l1 := lip m (m+6) (by omega)
      have l2 := lip (m+6+6*s) (m+w) (by omega)
      have m1 : B*e ≤ 6*18 := Nat.mul_le_mul b6 he'
      have m2 : B*w = 6*B + 6*(s*B) + B*e := by rw [he]; ring
      omega



end A372983.Distribution
