import A372983Bookkeeping
import A372983StepDensity
import A372983Extended

/-!
Formale Fassung von Formel (3): gleichmaessig in t und fuer jedes N ab 1.
Dazu die Endfassung fuer die ganze Klasse.
-/

namespace A372983.Distribution
open A372983 A372983.Family MeasureTheory Set

open Classical in
/-- Formel (3) mit ausgeschriebener Konstante, gleichmaessig in t und fuer jedes N ab 1. -/
theorem verteilung {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    |(((Finset.Icc 1 N).filter fun a => (f a : ℝ) - √(a:ℝ) ≤ t).card : ℝ)/N -
      ∫ s in Iic t, dichte i s| ≤ 2300/√(N:ℝ) := by
  rw [← ganz_karte, dichte_integral]
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hw : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hq : √(N:ℝ)*√(N:ℝ) = N := Real.mul_self_sqrt (by linarith)
  have hg (k : ℕ) := gew_rand i k t
  suffices h : |288*(ganz f t (N+1):ℝ) - N*∑ k ∈ Finset.range 7, gew i k t| ≤ 662400*√(N:ℝ) by
    have e : (ganz f t (N+1):ℝ)/N - (∑ k ∈ Finset.range 7, gew i k t)/288 =
        (288*(ganz f t (N+1):ℝ) - N*∑ k ∈ Finset.range 7, gew i k t)/(288*N) := by
      field_simp
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 288*N by linarith), div_le_div_iff₀ (by linarith) hw]
    calc _ ≤ 662400*√(N:ℝ)*√(N:ℝ) := mul_le_mul_of_nonneg_right h hw.le
      _ = 2300*(288*N) := by rw [mul_assoc, hq]; ring
  by_cases hn : 576 ≤ N
  · have hs : 24 ≤ N.sqrt := Nat.le_sqrt'.mpr hn
    have hs' : (24:ℝ) ≤ N.sqrt := by exact_mod_cast hs
    have hr' : (N.sqrt:ℝ) ≤ √(N:ℝ) := Real.nat_sqrt_le_real_sqrt
    obtain ⟨a,b⟩ := ganz_summe t (fun n hn => safe_from_phase hr hi hn) (N+1)
    have a' : (∑ k ∈ Finset.range 7, (teil f t k (N+1):ℝ)) ≤ ganz f t (N+1) := by exact_mod_cast a
    have b' : (ganz f t (N+1):ℝ) ≤ ∑ k ∈ Finset.range 7, (teil f t k (N+1):ℝ) + 576 := by
      exact_mod_cast b
    have h : |∑ k ∈ Finset.range 7, (288*(teil f t k (N+1):ℝ) - N*gew i k t)| ≤
        ∑ _k ∈ Finset.range 7, 93504*(N.sqrt:ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => ueberall hr hi k t hn)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h
    rw [abs_le] at h ⊢
    push_cast at h
    constructor <;> linarith
  · have h1 : (ganz f t (N+1):ℝ) ≤ N := by exact_mod_cast ganz_le f t N
    have h0 : (0:ℝ) ≤ ganz f t (N+1) := Nat.cast_nonneg _
    have g0 : 0 ≤ ∑ k ∈ Finset.range 7, gew i k t := Finset.sum_nonneg fun k _ => (hg k).1
    have g1 : ∑ k ∈ Finset.range 7, gew i k t ≤ 2016 := by
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range 7) => (hg k).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      push_cast at this
      linarith
    have hs : √(N:ℝ) ≤ 24 := by
      rw [show (24:ℝ) = √(24^2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by have : (N:ℝ) ≤ 575 := by exact_mod_cast (show N ≤ 575 by omega)
                                  linarith)
    have hNs : (N:ℝ) ≤ 24*√(N:ℝ) := by nlinarith
    have p0 : 0 ≤ (N:ℝ)*∑ k ∈ Finset.range 7, gew i k t := mul_nonneg (by linarith) g0
    have p1 : (N:ℝ)*∑ k ∈ Finset.range 7, gew i k t ≤ N*2016 :=
      mul_le_mul_of_nonneg_left g1 (by linarith)
    rw [abs_le]
    constructor <;> linarith

/-- Endfassung fuer die groessere Klasse min(x,z) ≤ 11y, y ≤ 7xz. Genau ein Typ i,
und dieser Typ legt alle Werte ab 551, alle ganzzahligen Grenzhaeufigkeiten und die
Grenzdichte der reellen Abweichung mit Fehler 2300/sqrt N fest. -/
theorem familie_voll {x y z : ℕ} (h : Weit x y z) :
    ∃! i : Fin 8, (∀ n, 551 ≤ n → seq x y z n = typ i n) ∧
      (∀ e : ℤ, Filter.Tendsto (fun N : ℕ => (anzahl (seq x y z) e N : ℝ)/N) Filter.atTop
        (nhds ((Q i e : ℝ)/288))) ∧
      ∀ t : ℝ, ∀ N : ℕ, 1 ≤ N →
        |(((Finset.Icc 1 N).filter fun a => (seq x y z a : ℝ) - √(a:ℝ) ≤ t).card : ℝ)/N -
          ∫ s in Iic t, dichte i s| ≤ 2300/√(N:ℝ) := by
  obtain ⟨hc,hd⟩ := kasten h
  have hr := seq_rec x y z
  have he : seq x y z 8 ≤ seq x y z 6 + seq x y z 7 + 8 :=
    (ordered hr 4).le.trans (Nat.div_le_self _ _)
  obtain ⟨i,hi⟩ := enter_box hr hc hd (by omega)
  have hi : Here (seq x y z) 0 i := hi
  obtain ⟨j,hj,hju⟩ := acht_kasten hr hc hd
  have hij : i = j := (eventual_iff hr (typ_rec j) hi (typ_here j)).mp ⟨551,hj⟩
  subst hij
  exact ⟨i,⟨hj,grenzwert hr hi,fun t N hN => verteilung hr hi t hN⟩,fun k hk => hju k hk.1⟩




end A372983.Distribution
