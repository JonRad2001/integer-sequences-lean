import A372983Class

/-!
Die drei Startschwellen als kleinste moegliche gemeinsame Schwellen.
Alle Differenzen stehen in den ganzen Zahlen, nichts wird abgeschnitten.
Die Gegenbeispiele sind die im Text genannten Starttripel.
-/

namespace A372983.Distribution
open A372983 A372983.Family

theorem auswertung (s : State) (hp : s.peak ≤ s.z) (l : ℕ) :
    seq s.x s.y s.z (4+l) = value (4+l) (advance l 4 s) := by
  rw [seq_build s.x s.y s.z s.peak]
  exact build_eval s hp l

/-- (3,1,1): Wert 11 an der Stelle 40, vorher hoechstens 9 und 9 kommt vor. -/
theorem beispiel_rekord : seq 3 1 1 40 = 11 ∧ (∀ t, 1 ≤ t → t < 40 → seq 3 1 1 t ≤ 9) ∧
    ∃ t, 1 ≤ t ∧ t < 40 ∧ seq 3 1 1 t = 9 := by
  have h9 : (advance 36 4 ⟨3,1,1,3⟩).peak = 9 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · refine (auswertung ⟨3,1,1,0⟩ (by decide) 36).trans ?_
    decide +kernel
  · intro t ht h
    have hs : Attached (seq 3 1 1) 4 ⟨3,1,1,3⟩ :=
      ⟨rfl,rfl,rfl,1,by decide,by decide,le_rfl⟩
    have hu : ∀ t, 1 ≤ t → t < 4 → seq 3 1 1 t ≤ 3 := by
      intro t ht h
      rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl | rfl | rfl <;> decide
    have := advance_upper (seq_rec 3 1 1) (by decide) hs hu 36 t ht h
    omega
  · have hs : Attached (seq 3 1 1) 4 ⟨3,1,1,3⟩ :=
      ⟨rfl,rfl,rfl,1,by decide,by decide,le_rfl⟩
    obtain ⟨k,hk,hkn,hv⟩ := (advance_attached (seq_rec 3 1 1) (by decide) hs 36).2.2.2
    have hu : ∀ t, 1 ≤ t → t < 4 → seq 3 1 1 t ≤ 3 := by
      intro t ht h
      rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl | rfl | rfl <;> decide
    have := advance_upper (seq_rec 3 1 1) (by decide) hs hu 36 k hk hkn
    exact ⟨k,hk,hkn,by omega⟩

theorem beispiel_unten : seq 1 4 53 174 = 10 ∧ Nat.sqrt 174 = 13 := by
  constructor
  · refine (auswertung ⟨1,4,53,0⟩ (by decide) 170).trans ?_
    decide +kernel
  · decide +kernel

theorem beispiel_oben : seq 5 6 11 195 = 18 ∧ Nat.sqrt 195 = 13 := by
  constructor
  · refine (auswertung ⟨5,6,11,0⟩ (by decide) 191).trans ?_
    decide +kernel
  · decide +kernel

/-- Rekordsprung: 41 ist die kleinste gemeinsame Schwelle. -/
theorem schwelle_rekord : IsLeast {N : ℕ | ∀ x y z, Zul x y z → ∀ n, N ≤ n →
    ∃ k, 1 ≤ k ∧ k < n ∧ seq x y z n ≤ seq x y z k + 1} 41 := by
  constructor
  · intro x y z h n hn
    exact (sharp_uniform (seq_rec x y z) (seq_starts h) n).1 hn
  · intro N hN
    by_contra hc
    obtain ⟨k,hk,hkn,hv⟩ := hN 3 1 1 (zul_fallend (by decide) (by decide) (by decide)) 40 (by omega)
    have := beispiel_rekord.2.1 k hk hkn
    rw [beispiel_rekord.1] at hv
    omega

/-- Untere Grenze: 175 ist die kleinste gemeinsame Schwelle. -/
theorem schwelle_unten : IsLeast {N : ℕ | ∀ x y z, Zul x y z → ∀ n, N ≤ n →
    (Nat.sqrt n : ℤ) - 2 ≤ (seq x y z n : ℤ)} 175 := by
  constructor
  · intro x y z h n hn
    have := (sharp_uniform (seq_rec x y z) (seq_starts h) n).2.1 hn
    omega
  · intro N hN
    by_contra hc
    have hv := hN 1 4 53 (by unfold Zul; decide) 174 (by omega)
    rw [beispiel_unten.1, beispiel_unten.2] at hv
    omega

/-- Obere Grenze: 196 ist die kleinste gemeinsame Schwelle. -/
theorem schwelle_oben : IsLeast {N : ℕ | ∀ x y z, Zul x y z → ∀ n, N ≤ n →
    (seq x y z n : ℤ) ≤ (Nat.sqrt n : ℤ) + 4} 196 := by
  constructor
  · intro x y z h n hn
    have := (sharp_uniform (seq_rec x y z) (seq_starts h) n).2.2 hn
    omega
  · intro N hN
    by_contra hc
    have hv := hN 5 6 11 (by unfold Zul; decide) 195 (by omega)
    rw [beispiel_oben.1, beispiel_oben.2] at hv
    omega

/-- Ausserhalb der Klasse gibt es keine gemeinsame Schwelle. Das ist das
Papierargument aus Abschnitt 1 mit den Startwerten (1,L,1). -/
theorem saege (K L : ℕ) (hL : 2^K*(4*K+3) ≤ L) (j : ℕ) (hj : 1 ≤ j) (hK : j ≤ K) :
    L ≤ 2^(j-1) * seq 1 L 1 (2*j) ∧ seq 1 L 1 (2*j-1) ≤ 1 ∧ seq 1 L 1 (2*j+1) ≤ 1 := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨by change L ≤ 2^0*L; omega, le_rfl, le_rfl⟩
  | succ j hj ih =>
    obtain ⟨h0,h1,h2⟩ := ih (by omega)
    have hgross : 4*(j+1)+2 ≤ seq 1 L 1 (2*j) := by
      by_contra! hc
      have hp : 2^(j-1) ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
      have := calc
        2^K*(4*K+3) ≤ 2^(j-1)*seq 1 L 1 (2*j) := hL.trans h0
        _ ≤ 2^K*seq 1 L 1 (2*j) := Nat.mul_le_mul_right _ hp
      have := Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos K)
      omega
    have e0 := seq_rec 1 L 1 (2*(j+1)) (by omega)
    rw [show 2*(j+1)-1 = 2*j+1 by omega, show 2*(j+1)-2 = 2*j by omega,
      show 2*(j+1)-3 = 2*j-1 by omega] at e0
    have e1 := seq_rec 1 L 1 (2*(j+1)+1) (by omega)
    rw [show 2*(j+1)+1-1 = 2*(j+1) by omega, show 2*(j+1)+1-2 = 2*j+1 by omega,
      show 2*(j+1)+1-3 = 2*j by omega] at e1
    set A := seq 1 L 1 (2*j)
    set B := seq 1 L 1 (2*j+1)
    set C := seq 1 L 1 (2*j-1)
    have unten : A ≤ 2*seq 1 L 1 (2*(j+1)) := by
      rcases (show C = 0 ∨ C = 1 by omega) with h | h <;> rw [e0,h] <;> omega
    have oben : seq 1 L 1 (2*(j+1)) ≤ A + 1 + 2*(j+1) := by
      rw [e0]
      exact (Nat.div_le_self _ _).trans (by omega)
    refine ⟨?_, by rw [show 2*(j+1)-1 = 2*j+1 by omega]; exact h2, ?_⟩
    · calc
        L ≤ 2^(j-1)*A := h0
        _ ≤ 2^(j-1)*(2*seq 1 L 1 (2*(j+1))) := Nat.mul_le_mul_left _ unten
        _ = 2^(j-1+1)*seq 1 L 1 (2*(j+1)) := by rw [pow_succ]; ring
        _ = _ := by rw [show j-1+1 = j+1-1 by omega]
    · rw [e1]
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      omega

theorem keine_gemeinsame_schwelle (N : ℕ) : ∃ L : ℕ, 1 ≤ L ∧
    (∃ n, N ≤ n ∧ (Nat.sqrt n : ℤ) + 4 < seq 1 L 1 n) ∧
    (∃ n, N ≤ n ∧ (seq 1 L 1 n : ℤ) < (Nat.sqrt n : ℤ) - 2) := by
  let K := N + 8
  let L := 2^K*(4*K+3)
  have hLp : 0 < L := Nat.mul_pos (Nat.two_pow_pos K) (by omega)
  obtain ⟨h0,_,h2⟩ := saege K L le_rfl K (by omega) le_rfl
  refine ⟨L, hLp, ⟨2*K, by omega, ?_⟩, ⟨2*K+1, by omega, ?_⟩⟩
  · have h8 : 2*(4*K+3) ≤ seq 1 L 1 (2*K) := by
      have : 2^(K-1)*(2*(4*K+3)) ≤ 2^(K-1)*seq 1 L 1 (2*K) := by
        calc
          _ = 2^(K-1+1)*(4*K+3) := by rw [pow_succ]; ring
          _ = L := by rw [show K-1+1 = K by omega]
          _ ≤ _ := h0
      exact Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos _)
    have := Nat.sqrt_le_self (2*K)
    omega
  · have : 4 ≤ Nat.sqrt (2*K+1) := Nat.le_sqrt'.mpr (by omega)
    omega






end A372983.Distribution
