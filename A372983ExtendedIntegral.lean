import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Hilfssatz: das Integral einer Stufe ueber (-∞,t]. -/

namespace A372983.Distribution.Stufe
open MeasureTheory Set

theorem stufe (a b c t : ℝ) :
    IntegrableOn ((Ioo a b).indicator fun _ => c) (Iic t) ∧
    ∫ s in Iic t, (Ioo a b).indicator (fun _ => c) s = c * max 0 (min b t - a) := by
  constructor
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)
  · rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    rcases lt_or_ge t b with h1 | h1
    · have : Iic t ∩ Ioo a b = Ioc a t := by
        ext s; constructor
        · rintro ⟨h2,h3,_⟩; exact ⟨h3,h2⟩
        · rintro ⟨h2,h3⟩; exact ⟨h3,h2,lt_of_le_of_lt h3 h1⟩
      rw [this, min_eq_right h1.le, Real.volume_real_Ioc, max_comm]
    · have : Iic t ∩ Ioo a b = Ioo a b := by
        ext s; constructor
        · rintro ⟨_,h3⟩; exact h3
        · rintro h3; exact ⟨h3.2.le.trans h1,h3⟩
      rw [this, min_eq_left h1, Real.volume_real_Ioo, max_comm]



end A372983.Distribution.Stufe
