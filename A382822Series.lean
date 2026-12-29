import A382822Domino
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
OEIS A098482, defined by the expansion of 1/sqrt((1-X)^2 - 4*X^4).
Over the formal power series ring over the integers this means precisely
constant coefficient 1 and multiplication of its square by the radicand
giving 1. We prove existence and uniqueness and the fixed-point identity
directly for this definition. No convergence assumption is needed.
-/

namespace A382822.Domino
open PowerSeries

private def T (k : ℤ) : ℤ⟦X⟧ := mk (fun n => (tiles n k : ℤ))

private theorem ct (n : ℕ) (k : ℤ) : coeff n (T k) = (tiles n k : ℤ) := by
  rw [T, coeff_mk]

private theorem tile_sym (n : ℕ) (k : ℤ) : tiles n (-k) = tiles n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 => simp [tiles]
    | 1 => simp [tiles]
    | n+2 =>
      rw [tiles, tiles, ih (n+1) (by omega), show -k-1 = -(k+1) by omega,
        show -k+1 = -(k-1) by omega, ih n (by omega), ih n (by omega)]
      omega

private theorem eq_series (k : ℤ) :
    (1-X)*T k = (if k = 0 then 1 else 0) + X^2*(T (k-1) + T (k+1)) := by
  rw [sub_mul, one_mul, pow_two, mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_sub, map_add]
  match n with
  | 0 =>
    rw [coeff_zero_X_mul, coeff_zero_X_mul, ct, tiles]
    by_cases h : k = 0 <;> simp [h]
  | 1 =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, ct, ct, tiles, tiles]
    by_cases h : k = 0 <;> simp [h]
  | n+2 =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, map_add,
      ct, ct, ct, ct, tiles]
    have hz : coeff (n+2) (if k = 0 then (1:ℤ⟦X⟧) else 0) = 0 := by
      by_cases h : k = 0 <;> simp [h, coeff_one]
    rw [hz]
    omega

private theorem recT (k : ℕ) :
    (1-X)*T ((k:ℤ)+1) = X^2*(T k + T ((k:ℤ)+2)) := by
  rw [eq_series, if_neg (by omega), zero_add,
    show (k:ℤ)+1-1 = k by omega, show (k:ℤ)+1+1 = (k:ℤ)+2 by omega]

private noncomputable def R (k : ℕ) : ℤ⟦X⟧ := T 0 * T ((k:ℤ)+1) - T 1 * T k

private theorem recR (k : ℕ) :
    (1-X)*R (k+1) = X^2*(R k + R (k+2)) := by
  have hh := recT (k+1)
  simp only [Nat.cast_add, Nat.cast_one, show (k:ℤ)+1+1 = (k:ℤ)+2 by omega,
    show (k:ℤ)+1+2 = (k:ℤ)+3 by omega] at hh
  unfold R
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show (k:ℤ)+1+1 = (k:ℤ)+2 by omega, show (k:ℤ)+2+1 = (k:ℤ)+3 by omega]
  rw [mul_sub, mul_left_comm (1-X) (T 0), mul_left_comm (1-X) (T 1), hh, recT k]
  ring

/-- The homogeneous recurrence has only the zero solution with R(0)=0.
Inducting on the coefficient number avoids division by X. -/
private theorem coeffR (n k : ℕ) : coeff n (R k) = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases k with
    | zero =>
      have hr : R 0 = 0 := by simp [R, mul_comm]
      rw [hr, map_zero]
    | succ k =>
      have h := congrArg (coeff n) (recR k)
      rw [sub_mul, one_mul, pow_two, mul_assoc, map_sub] at h
      match n with
      | 0 =>
        rw [coeff_zero_X_mul, coeff_zero_X_mul, sub_zero] at h
        exact h
      | 1 =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, ih 0 (by omega), sub_zero] at h
        exact h
      | n+2 =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, map_add,
          ih (n+1) (by omega), ih n (by omega), ih n (by omega), sub_zero, add_zero] at h
        exact h

private theorem cross : T 0*T 2 = T 1*T 1 := by
  have h : R 1 = 0 := (forall_coeff_eq_zero _).mp (fun n => coeffR n 1)
  unfold R at h
  rw [Nat.cast_one, show (1:ℤ)+1 = 2 by decide] at h
  exact sub_eq_zero.mp h

private theorem origin : (1-X)*T 0 - 2*X^2*T 1 = 1 := by
  have he : T (-1) = T 1 := by
    apply PowerSeries.ext
    intro n
    rw [ct, ct, tile_sym]
  rw [eq_series, if_pos rfl, show (0:ℤ)-1 = -1 by decide, show (0:ℤ)+1 = 1 by decide, he]
  ring

private theorem square_identity : ((1-X)^2-4*X^4)*(T 0)^2 = 1 := by
  have h : (1-X)*T 1 = X^2*(T 0+T 2) := by simpa using recT 0
  calc
    _ = ((1-X)*T 0 - 2*X^2*T 1)^2 +
        4*X^2*(T 0*((1-X)*T 1 - X^2*(T 0+T 2)) + X^2*(T 0*T 2 - T 1*T 1)) := by ring
    _ = 1 := by rw [origin, h, cross]; ring

/-- Exact specification of the formal expansion in the OEIS title. -/
def IsA098482 (P : ℤ⟦X⟧) : Prop :=
  coeff 0 P = 1 ∧ ((1-X)^2 - 4*X^4) * P^2 = 1

/-- The series constructed from the finite binomial sums. -/
def series : ℤ⟦X⟧ := mk fun n => (a098482 n : ℤ)

theorem series_spec : IsA098482 series := by
  have hs : series = T 0 := by
    apply PowerSeries.ext
    intro n
    rw [series, coeff_mk, ct, ← balanced_binomial, balanced]
  rw [hs]
  exact ⟨by rw [ct, tiles, if_pos rfl, Nat.cast_one], square_identity⟩

theorem series_unique {P : ℤ⟦X⟧} (h : IsA098482 P) : P = series := by
  have hs : P^2 = series^2 := by
    calc
      P^2 = P^2 * (((1-X)^2 - 4*X^4) * series^2) := by rw [series_spec.2, mul_one]
      _ = (((1-X)^2 - 4*X^4) * P^2) * series^2 := by ring
      _ = series^2 := by rw [h.2, one_mul]
  have hne : P + series ≠ 0 := by
    intro he
    have hh := congrArg (coeff 0) he
    rw [map_add, h.1, series_spec.1, map_zero] at hh
    omega
  have he : (P-series)*(P+series) = 0 := by
    calc
      _ = P^2-series^2 := by ring
      _ = 0 := by rw [hs, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne)

/-- Coefficients in the formal definition of A098482 equal the binomial sum. -/
theorem coeff_a098482 {P : ℤ⟦X⟧} (h : IsA098482 P) (n : ℕ) :
    coeff n P = (a098482 n : ℤ) := by
  rw [series_unique h, series, coeff_mk]

/-- Fixed point count from the original generating-function definition. -/
theorem fixed_point_count_series {P : ℤ⟦X⟧} (h : IsA098482 P) (N : ℕ) (hN : 3 ≤ N) :
    2 * (fixedBelow N : ℤ) = coeff (N-1) P + 2 * coeff (N-2) P + 5 := by
  rw [coeff_a098482 h, coeff_a098482 h]
  have := fixed_point_count_binomial N hN
  omega

#print axioms series_spec
#print axioms series_unique
#print axioms coeff_a098482
#print axioms fixed_point_count_series

end A382822.Domino
