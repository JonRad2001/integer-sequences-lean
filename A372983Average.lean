import A372983Counts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! Der gemessene Mittelwert der ganzzahligen Abweichung strebt gegen 3/4. -/

namespace A372983.Distribution
open A372983 A372983.Family Filter Topology

theorem anzahl_schritt (f : ℕ → ℕ) (k N : ℕ) : anzahl f ((k:ℤ)-2) (N+1) =
    anzahl f ((k:ℤ)-2) N + if k = f (N+1) + 2 - (N+1).sqrt ∧ (N+1).sqrt ≤ f (N+1) + 2
      then 1 else 0 := by
  rw [anzahl_tally, anzahl_tally, tally]
  congr 1
  exact if_congr (by omega) rfl rfl

theorem mittel_ganz {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, ((f n : ℝ) - (Nat.sqrt n : ℝ)))/N) atTop
      (𝓝 (3/4)) := by
  let c : ℝ := (∑ n ∈ Finset.Icc 1 575, ((f n : ℝ) - (Nat.sqrt n : ℝ))) -
    ∑ k ∈ Finset.range 7, ((k:ℝ)-2)*(anzahl f ((k:ℤ)-2) 575 : ℝ)
  have key : ∀ N, 575 ≤ N → ∑ n ∈ Finset.Icc 1 N, ((f n : ℝ) - (Nat.sqrt n : ℝ)) =
      ∑ k ∈ Finset.range 7, ((k:ℝ)-2)*(anzahl f ((k:ℤ)-2) N : ℝ) + c := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => unfold c; ring
    | succ N hN ih =>
      obtain ⟨h1,h2,_⟩ := safe_from_phase hr hi (n:=N+1) (by omega)
      have e : ∑ k ∈ Finset.range 7, ((k:ℝ)-2)*(anzahl f ((k:ℤ)-2) (N+1) : ℝ) =
          ∑ k ∈ Finset.range 7, ((k:ℝ)-2)*(anzahl f ((k:ℤ)-2) N : ℝ) +
            ((f (N+1) : ℝ) - (Nat.sqrt (N+1) : ℝ)) := by
        have hs : ∀ k ∈ Finset.range 7, ((k:ℝ)-2)*(anzahl f ((k:ℤ)-2) (N+1) : ℝ) =
            ((k:ℝ)-2)*(anzahl f ((k:ℤ)-2) N : ℝ) +
              if k = f (N+1) + 2 - (N+1).sqrt then ((k:ℝ)-2) else 0 := by
          intro k _
          rw [anzahl_schritt]
          by_cases hk : k = f (N+1) + 2 - (N+1).sqrt
          · rw [if_pos ⟨hk,h1⟩, if_pos hk]; push_cast; ring
          · rw [if_neg (fun h => hk h.1), if_neg hk]; push_cast; ring
        rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_ite_eq',
          if_pos (Finset.mem_range.mpr (by omega)), Nat.cast_sub h1]
        push_cast
        ring
      rw [Finset.sum_Icc_succ_top (by omega), ih, e]
      ring
  have hq : ∑ k ∈ Finset.range 7, ((k:ℝ)-2)*((Q i ((k:ℤ)-2) : ℝ)/288) = 3/4 := by
    have h : ∑ k : Fin 7, ((k.val:ℝ)-2) * (Q i ((k.val:ℤ)-2) : ℝ) = 216 := by
      exact_mod_cast Q_mittel i
    rw [Finset.sum_range]
    simp only [← mul_div_assoc, ← Finset.sum_div, h]
    norm_num
  have hl : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range 7,
      ((k:ℝ)-2)*((anzahl f ((k:ℤ)-2) N : ℝ)/N)) atTop (𝓝 (3/4)) := by
    rw [← hq]
    exact tendsto_finsetSum _ fun k _ => (grenzwert hr hi _).const_mul _
  have hg := hl.add (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [add_zero] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_ge_atTop 575] with N hN
  rw [key N hN, add_div, Finset.sum_div]
  simp only [mul_div_assoc]



end A372983.Distribution
