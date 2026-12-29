import A372983Totals
import A372983ExtendedIntegral

/-! Die Stufendichte aus Abschnitt 6 und ihr Integral bis t. -/

namespace A372983.Distribution
open A372983 A372983.Family MeasureTheory Set

/-- Die Stufendichte g aus Abschnitt 6, mit h = k-2. -/
noncomputable def dichte (i : Fin 8) (s : ℝ) : ℝ := ∑ k ∈ Finset.range 7,
  ((Ioo ((k:ℝ)-2-1/2) ((k:ℝ)-2)).indicator (fun _ => (gA i k:ℝ)/144) s +
   (Ioo ((k:ℝ)-2-1) ((k:ℝ)-2-1/2)).indicator (fun _ => (gB i k:ℝ)/144) s)

theorem klemm_a (h t : ℝ) : klemm (1-2*(h-t)) = 2*max 0 (min h t - (h-1/2)) := by
  rcases le_total h t with h1 | h1
  · rw [min_eq_left h1, klemm_eins (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right h1]
    rcases le_total (1-2*(h-t)) 0 with h2 | h2
    · rw [klemm_null h2, max_eq_left (by linarith)]; ring
    · rw [klemm_mitte h2 (by linarith), max_eq_right (by linarith)]; ring

theorem klemm_b (h t : ℝ) : klemm (2-2*(h-t)) = 2*max 0 (min (h-1/2) t - (h-1)) := by
  have := klemm_a (h-1/2) t
  rw [show 1-2*(h-1/2-t) = 2-2*(h-t) by ring, show h-1/2-1/2 = h-1 by ring] at this
  exact this

theorem dichte_integral (i : Fin 8) (t : ℝ) :
    ∫ s in Iic t, dichte i s = (∑ k ∈ Finset.range 7, gew i k t)/288 := by
  unfold dichte
  have ia (k : ℕ) := Stufe.stufe ((k:ℝ)-2-1/2) ((k:ℝ)-2) ((gA i k:ℝ)/144) t
  have ib (k : ℕ) := Stufe.stufe ((k:ℝ)-2-1) ((k:ℝ)-2-1/2) ((gB i k:ℝ)/144) t
  have hi : ∀ k ∈ Finset.range 7, Integrable (fun s =>
      (Ioo ((k:ℝ)-2-1/2) ((k:ℝ)-2)).indicator (fun _ => (gA i k:ℝ)/144) s +
      (Ioo ((k:ℝ)-2-1) ((k:ℝ)-2-1/2)).indicator (fun _ => (gB i k:ℝ)/144) s)
      (volume.restrict (Iic t)) := fun k _ => (ia k).1.add (ib k).1
  rw [integral_finsetSum _ hi, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (ia k).1 (ib k).1, (ia k).2, (ib k).2, gew, c1, c2, klemm_a, klemm_b]
  ring



end A372983.Distribution
