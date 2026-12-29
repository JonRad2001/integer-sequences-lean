import A372983Patterns
import Mathlib.Analysis.Real.Sqrt

/-!
Formale Fassung von Abschnitt 6, zweiter Teil: die Verteilungsfunktion von a_n - sqrt n
mit gleichmaessiger Fehlerschranke, also Formel (3).
-/

namespace A372983.Distribution
open A372983 A372983.Family

noncomputable def klemm (x : ℝ) : ℝ := max 0 (min 1 x)

theorem klemm_rand (x : ℝ) : 0 ≤ klemm x ∧ klemm x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem klemm_eins {x : ℝ} (h : 1 ≤ x) : klemm x = 1 := by
  rw [klemm, min_eq_left h, max_eq_right zero_le_one]
theorem klemm_null {x : ℝ} (h : x ≤ 0) : klemm x = 0 := by
  rw [klemm, min_eq_right (by linarith), max_eq_left h]
theorem klemm_mitte {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : klemm x = x := by
  rw [klemm, min_eq_right h', max_eq_right h]

/-- Die Bedingung m+θ ≤ sqrt(m^2+v) ist eine Schwelle in v, bis auf 3 gleich 2mθ. -/
theorem stelle (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) : ∃ V : ℕ, V ≤ 2*m+1 ∧
    (∀ v : ℕ, v < 2*m+1 → ((m:ℝ)+θ ≤ √((m^2+v : ℕ):ℝ) ↔ V ≤ v)) ∧
    |(m:ℝ) - ((min V m : ℕ):ℝ) - m*klemm (1-2*θ)| ≤ 3 ∧
    |(m:ℝ) + 1 - ((V-m : ℕ):ℝ) - m*klemm (2-2*θ)| ≤ 3 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rcases le_or_gt θ 0 with h0 | h0
  · refine ⟨0, by omega, fun v _ => ?_, ?_, ?_⟩
    · have : (m:ℝ) ≤ √((m^2+v : ℕ):ℝ) := by
        apply Real.le_sqrt_of_sq_le
        push_cast
        have : (0:ℝ) ≤ v := Nat.cast_nonneg v
        linarith
      exact ⟨fun _ => Nat.zero_le v, fun _ => by linarith⟩
    · rw [klemm_eins (by linarith), Nat.zero_min]
      norm_num
    · rw [klemm_eins (by linarith), Nat.zero_sub]
      norm_num
  rcases le_or_gt 1 θ with h1 | h1
  · refine ⟨2*m+1, le_rfl, fun v hv => ?_, ?_, ?_⟩
    · have : √((m^2+v : ℕ):ℝ) < m+1 := by
        rw [Real.sqrt_lt' (by linarith)]
        have : (v:ℝ) < 2*m+1 := by exact_mod_cast hv
        push_cast
        nlinarith
      exact ⟨fun h => by linarith, fun h => by omega⟩
    · rw [klemm_null (by linarith), min_eq_right (by omega)]
      norm_num
    · rw [klemm_null (by linarith), show 2*m+1-m = m+1 by omega]
      push_cast
      norm_num
  · have hc1 := Nat.le_ceil (2*(m:ℝ)*θ+θ^2)
    have hc2 := Nat.ceil_lt_add_one (show 0 ≤ 2*(m:ℝ)*θ+θ^2 by positivity)
    have hq : θ^2 < 1 := by nlinarith
    have hq' : 0 < θ^2 := by positivity
    have hp : (m:ℝ)*θ < m := by nlinarith
    refine ⟨⌈2*(m:ℝ)*θ+θ^2⌉₊, ?_, fun v _ => ?_, ?_⟩
    · apply Nat.ceil_le.mpr
      push_cast
      linarith
    · rw [Nat.ceil_le, Real.le_sqrt' (by linarith)]
      push_cast
      rw [show ((m:ℝ)+θ)^2 = m^2+(2*m*θ+θ^2) by ring]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    generalize ⌈2*(m:ℝ)*θ+θ^2⌉₊ = V at *
    rcases le_total θ (1/2) with h2 | h2
    · have hp2 : (m:ℝ)*θ ≤ m/2 := by nlinarith
      rw [klemm_mitte (by linarith) (by linarith), klemm_eins (by linarith)]
      rcases le_total V m with h | h
      · have h' : (V:ℝ) ≤ m := by exact_mod_cast h
        rw [min_eq_left h, Nat.sub_eq_zero_of_le h, abs_le, abs_le]
        push_cast
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith
      · have h' : (m:ℝ) ≤ V := by exact_mod_cast h
        rw [min_eq_right h, Nat.cast_sub h, abs_le, abs_le]
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith
    · have hp2 : (m:ℝ)/2 ≤ m*θ := by nlinarith
      rw [klemm_null (by linarith), klemm_mitte (by linarith) (by linarith)]
      rcases le_total V m with h | h
      · have h' : (V:ℝ) ≤ m := by exact_mod_cast h
        rw [min_eq_left h, Nat.sub_eq_zero_of_le h, abs_le, abs_le]
        push_cast
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith
      · have h' : (m:ℝ) ≤ V := by exact_mod_cast h
        rw [min_eq_right h, Nat.cast_sub h, abs_le, abs_le]
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith

open Classical in
/-- Stellen 1 ≤ a < n mit ganzzahliger Abweichung k-2 und reeller Abweichung hoechstens t. -/
noncomputable def teil (f : ℕ → ℕ) (t : ℝ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => teil f t k n +
      if 1 ≤ n ∧ f n + 2 = n.sqrt + k ∧ (f n : ℝ) - √(n:ℝ) ≤ t then 1 else 0

theorem teil_zeile {f : ℕ → ℕ} {m k V : ℕ} {t : ℝ} (hm : 1 ≤ m)
    (hV : ∀ v : ℕ, v < 2*m+1 → ((m:ℝ)+((k:ℝ)-2-t) ≤ √((m^2+v : ℕ):ℝ) ↔ V ≤ v)) :
    ∀ v, v ≤ 2*m+1 → teil f t k (m^2+v) + tally f k (m^2+min v V) =
      teil f t k (m^2) + tally f k (m^2+v) := by
  intro v
  induction v with
  | zero => intro _; simp
  | succ v ih =>
    intro hv
    have h := ih (by omega)
    have hs : (m^2+v).sqrt = m := Nat.sqrt_add_eq' _ (by omega)
    have hn : 1 ≤ m^2+v := by nlinarith
    have key : (f (m^2+v) + 2 = m+k ∧ (f (m^2+v) : ℝ) - √((m^2+v : ℕ):ℝ) ≤ t) ↔
        (f (m^2+v) + 2 = m+k ∧ V ≤ v) := by
      refine and_congr_right fun hf => ?_
      rw [← hV v (by omega)]
      have : (f (m^2+v) : ℝ) + 2 = m + k := by exact_mod_cast hf
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    rw [show m^2+(v+1) = m^2+v+1 by omega, teil, tally, hs]
    simp only [hn, true_and, key]
    by_cases hc : v < V
    · rw [min_eq_left (by omega : v+1 ≤ V), show m^2+(v+1) = m^2+v+1 by omega, tally, hs]
      rw [min_eq_left hc.le] at h
      simp only [hn, true_and, show ¬ V ≤ v by omega, and_false, if_false]
      omega
    · rw [min_eq_right (by omega : V ≤ v+1)]
      rw [min_eq_right (by omega : V ≤ v)] at h
      simp only [show V ≤ v by omega, and_true]
      omega

/-- Die beiden Gewichte eines Vorkommens der Abweichung k-2. -/
noncomputable def c1 (k : ℕ) (t : ℝ) : ℝ := klemm (1-2*((k:ℝ)-2-t))
noncomputable def c2 (k : ℕ) (t : ℝ) : ℝ := klemm (2-2*((k:ℝ)-2-t))

theorem zeile {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} {j : ℕ} (hi : Here f j i)
    {r : ℕ} (hu : r < 6) {m : ℕ} (hm : m = 24+r+6*j) (k : ℕ) (t : ℝ) :
    |6*((teil f t k ((m+1)^2) : ℝ) - teil f t k (m^2)) -
      m*(za i r k*c1 k t + zb i r k*c2 k t)| ≤ 1240 := by
  obtain ⟨V,hV,hv,ha,hb⟩ := stelle m (by omega) ((k:ℝ)-2-t)
  have h := teil_zeile (f:=f) (by omega) hv (2*m+1) le_rfl
  obtain ⟨l1,l2⟩ := linear hr hi hu hm k (2*m+1) le_rfl
  obtain ⟨l3,l4⟩ := linear hr hi hu hm k V hV
  rw [min_eq_right hV, show m^2+(2*m+1) = (m+1)^2 by ring] at h
  rw [show m^2+(2*m+1) = (m+1)^2 by ring, min_eq_right (by omega),
    show 2*m+1-m = m+1 by omega] at l1 l2
  have a6 : (za i r k:ℝ) ≤ 6 := by exact_mod_cast counts_le _ _ _ _ _
  have b6 : (zb i r k:ℝ) ≤ 6 := by exact_mod_cast counts_le _ _ _ _ _
  have a0 : (0:ℝ) ≤ za i r k := Nat.cast_nonneg _
  have b0 : (0:ℝ) ≤ zb i r k := Nat.cast_nonneg _
  have h' : (teil f t k ((m+1)^2):ℝ) + tally f k (m^2+V) =
      teil f t k (m^2) + tally f k ((m+1)^2) := by exact_mod_cast h
  have l1' : 6*(tally f k ((m+1)^2):ℝ) ≤
      6*tally f k (m^2) + za i r k*m + zb i r k*(m+1) + 600 := by exact_mod_cast l1
  have l2' : 6*(tally f k (m^2):ℝ) + za i r k*m + zb i r k*(m+1) ≤
      6*tally f k ((m+1)^2) + 600 := by exact_mod_cast l2
  have l3' : 6*(tally f k (m^2+V):ℝ) ≤ 6*tally f k (m^2) +
      za i r k*((min V m : ℕ):ℝ) + zb i r k*((V-m : ℕ):ℝ) + 600 := by exact_mod_cast l3
  have l4' : 6*(tally f k (m^2):ℝ) + za i r k*((min V m : ℕ):ℝ) + zb i r k*((V-m : ℕ):ℝ) ≤
      6*tally f k (m^2+V) + 600 := by exact_mod_cast l4
  have e1 : |(za i r k:ℝ)*((m:ℝ) - ((min V m : ℕ):ℝ) - m*klemm (1-2*((k:ℝ)-2-t)))| ≤ 6*3 := by
    rw [abs_mul, abs_of_nonneg a0]
    exact mul_le_mul a6 ha (abs_nonneg _) (by norm_num)
  have e2 : |(zb i r k:ℝ)*((m:ℝ) + 1 - ((V-m : ℕ):ℝ) - m*klemm (2-2*((k:ℝ)-2-t)))| ≤ 6*3 := by
    rw [abs_mul, abs_of_nonneg b0]
    exact mul_le_mul b6 hb (abs_nonneg _) (by norm_num)
  rw [abs_le] at e1 e2 ⊢
  unfold c1 c2
  constructor <;> linarith



end A372983.Distribution
