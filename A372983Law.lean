import A372983Frequency
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
For each solution with an admissible start, there is a phase whose
histogram gives all seven limiting frequencies. The original seed
(1,2,4) has law [9,39,75,85,55,22,3]/288 in increasing error order.
-/

namespace A372983.Family

open Filter Real
open scoped Real Topology

theorem real_discrepancy {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (k : Fin 7) (n : ℕ) (hn : 576 ≤ n) :
    (weight i k:ℝ)/288 - 100/√(n:ℝ) ≤ (tally f k (n+1):ℝ)/n ∧
    (tally f k (n+1):ℝ)/n ≤ (weight i k:ℝ)/288 + 100/√(n:ℝ) := by
  obtain ⟨hl,hu⟩ := discrepancy hr hi k n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs : 0 < √(n:ℝ) := by positivity
  have hroot := Real.nat_sqrt_le_real_sqrt (a:=n)
  have hl' : (weight i k:ℝ)*n ≤ 288*tally f k (n+1) + 28000*(n.sqrt:ℝ) := by
    exact_mod_cast hl
  have hu' : 288*(tally f k (n+1):ℝ) ≤ (weight i k:ℝ)*n + 28000*(n.sqrt:ℝ) := by
    exact_mod_cast hu
  have he : 100/√(n:ℝ)*(n:ℝ) = 100*√(n:ℝ) := by
    calc
      _ = 100/√(n:ℝ)*(√(n:ℝ)*√(n:ℝ)) := by rw [Real.mul_self_sqrt hn'.le]
      _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hs.ne']
  constructor
  · rw [le_div_iff₀ hn',sub_mul,he]
    linarith
  · rw [div_le_iff₀ hn',add_mul,he]
    linarith

theorem limiting_frequency {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (k : Fin 7) : Tendsto (fun n : ℕ => (tally f k (n+1):ℝ)/n) atTop
      (𝓝 ((weight i k:ℝ)/288)) := by
  have h : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds.div_atTop h (a:=(100:ℝ))).const_sub ((weight i k:ℝ)/288)
  have hu := (tendsto_const_nhds.div_atTop h (a:=(100:ℝ))).const_add ((weight i k:ℝ)/288)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 576] with n hn
    exact (real_discrepancy hr hi k n hn).1
  · filter_upwards [eventually_ge_atTop 576] with n hn
    exact (real_discrepancy hr hi k n hn).2

theorem family_law {f : ℕ → ℕ} (hr : Rec f) (hi : Starts f) :
    ∃ i : Fin 8, ∀ k : Fin 7, Tendsto (fun n : ℕ => (tally f k (n+1):ℝ)/n) atTop
      (𝓝 ((weight i k:ℝ)/288)) := by
  obtain ⟨i,h⟩ := phase_exists hr hi
  exact ⟨i,limiting_frequency hr (h 0)⟩

theorem original_law (k : Fin 7) :
    Tendsto (fun n : ℕ => (tally a k (n+1):ℝ)/n) atTop
      (𝓝 ((([9,39,75,85,55,22,3] : List ℕ).getD k.val 0 : ℝ)/288)) :=
  limiting_frequency original_rec original_phase k






end A372983.Family
