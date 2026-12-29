import A372983Measure
import A372983Value
import A372983Average

/-!
Die Momente aus Abschnitt 5 und 6 als Grenzwerte der gemessenen Groessen:
Mittelwert 3/4 fuer a_n - floor(sqrt n), Mittelwert 1/4 und die vier Varianzen
fuer a_n - sqrt n. Dazu die Endfassung fuer die ganze Klasse.
-/

namespace A372983.Distribution
open A372983 A372983.Family Filter Topology

noncomputable def varianz (i : Fin 8) : ℝ :=
  match i.val with
  | 0 | 1 | 2 | 3 => 113/72
  | 4 | 5 => 77/48
  | 6 => 197/144
  | _ => 209/144

theorem varianz_wert (i : Fin 8) : (M2 i : ℝ)/3456 - (1/4)^2 = varianz i := by
  rw [M2_wert]
  fin_cases i <;> norm_num [varianz]

theorem momente {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, ((f n : ℝ) - √(n:ℝ)))/N) atTop (𝓝 (1/4)) ∧
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, ((f n : ℝ) - √(n:ℝ))^2)/N -
      ((∑ n ∈ Finset.Icc 1 N, ((f n : ℝ) - √(n:ℝ)))/N)^2) atTop (𝓝 (varianz i)) := by
  have h1 := mittel_phi hr hi 1 0
  have h2 := mittel_phi hr hi 0 2
  rw [L_wert] at h1 h2
  have e1 : ∀ x, phi 1 0 x = x := fun x => by unfold phi; ring
  have e2 : ∀ x, phi 0 2 x = x^2 := fun x => by unfold phi; ring
  simp only [e1, D] at h1
  simp only [e2, D] at h2
  rw [show (1:ℝ)/4+0/2*((M2 i:ℝ)/3456) = 1/4 by ring] at h1
  rw [show (0:ℝ)/4+2/2*((M2 i:ℝ)/3456) = (M2 i:ℝ)/3456 by ring] at h2
  refine ⟨h1, ?_⟩
  rw [← varianz_wert]
  exact h2.sub (h1.pow 2)

/-- Alles zusammen fuer die groessere Klasse: genau ein Typ i, und dieser Typ legt die
Werte ab 551, beide Mittelwerte und die Varianz fest. -/
theorem momente_klasse {x y z : ℕ} (h : Weit x y z) :
    ∃! i : Fin 8, (∀ n, 551 ≤ n → seq x y z n = typ i n) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
        ((seq x y z n : ℝ) - (Nat.sqrt n : ℝ)))/N) atTop (𝓝 (3/4)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
        ((seq x y z n : ℝ) - √(n:ℝ)))/N) atTop (𝓝 (1/4)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, ((seq x y z n : ℝ) - √(n:ℝ))^2)/N -
        ((∑ n ∈ Finset.Icc 1 N, ((seq x y z n : ℝ) - √(n:ℝ)))/N)^2) atTop (𝓝 (varianz i)) := by
  obtain ⟨hc,hd⟩ := kasten h
  have hr := seq_rec x y z
  have he : seq x y z 8 ≤ seq x y z 6 + seq x y z 7 + 8 :=
    (ordered hr 4).le.trans (Nat.div_le_self _ _)
  obtain ⟨i,hi⟩ := enter_box hr hc hd (by omega)
  have hi : Here (seq x y z) 0 i := hi
  obtain ⟨j,hj,hju⟩ := acht_kasten hr hc hd
  have hij : i = j := (eventual_iff hr (typ_rec j) hi (typ_here j)).mp ⟨551,hj⟩
  subst hij
  exact ⟨i,⟨hj,mittel_ganz hr hi,(momente hr hi).1,(momente hr hi).2⟩,fun k hk => hju k hk.1⟩




end A372983.Distribution
