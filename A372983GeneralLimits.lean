import A372983Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp

namespace A372983.General

open Filter Set
open scoped Topology

/-- A subsequential limit which is also an eventual upper envelope. -/
structure Peak (x : ℕ → ℝ) (M : ℝ) : Prop where
  attained : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (x ∘ φ) atTop (𝓝 M)
  upper : ∀ r : ℝ, M < r → ∀ᶠ n in atTop, x n < r

theorem has_peak {x : ℕ → ℝ} {a b : ℝ} (h : ∀ n, a ≤ x n ∧ x n ≤ b) :
    ∃ M, Peak x M ∧ a ≤ M ∧ M ≤ b := by
  have hl := isBoundedUnder_of_eventually_ge
    (f:=atTop) (u:=x) (a:=a) (Eventually.of_forall fun n => (h n).1)
  have hu := isBoundedUnder_of_eventually_le
    (f:=atTop) (u:=x) (a:=b) (Eventually.of_forall fun n => (h n).2)
  obtain ⟨φ,hφ,hp⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hu
  refine ⟨limsup x atTop,⟨⟨φ,hp,hφ⟩,fun _ hr => eventually_lt_of_limsup_lt hr hu⟩,
    ge_of_tendsto hφ (Eventually.of_forall fun n => (h (φ n)).1),
    le_of_tendsto hφ (Eventually.of_forall fun n => (h (φ n)).2)⟩

theorem Peak.limit_le {x : ℕ → ℝ} {M t : ℝ} (h : Peak x M) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (ht : Tendsto (x ∘ φ) atTop (𝓝 t)) : t ≤ M := by
  by_contra! h'
  have := le_of_tendsto ht ((hφ.eventually (h.upper ((M+t)/2) (by linarith))).mono
    fun _ hu => hu.le)
  linarith

theorem Peak.tends {x : ℕ → ℝ} {M : ℝ} (h : Peak x M) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hl : ∀ᶠ n in atTop, M ≤ x (φ n)) :
    Tendsto (x ∘ φ) atTop (𝓝 M) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl,hφ.eventually (h.upper (M+ε) (by linarith))] with i hi hu
  rw [Real.dist_eq,Function.comp_apply,abs_of_nonneg (by linarith)]
  linarith

theorem compact_diagonal {x : ℕ → ℕ → ℝ} {a b : ℝ} (h : ∀ n i, x n i ∈ Icc a b) :
    ∃ y : ℕ → ℝ, (∀ i, y i ∈ Icc a b) ∧ ∃ φ : ℕ → ℕ,
      Tendsto φ atTop atTop ∧ ∀ i, Tendsto (fun n => x (φ n) i) atTop (𝓝 (y i)) := by
  have hc : IsCompact {y : ℕ → ℝ | ∀ i, y i ∈ Icc a b} :=
    isCompact_pi_infinite (s:=fun _ : ℕ => Icc a b) fun _ => isCompact_Icc
  obtain ⟨y,hy,φ,hφ,ht⟩ := hc.tendsto_subseq (x:=x) h
  exact ⟨y,hy,φ,hφ.tendsto_atTop,tendsto_pi_nhds.mp ht⟩

theorem integer_limit {x : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun n => (x n : ℝ)) atTop (𝓝 a)) :
    ∃ k : ℕ, (k:ℝ)=a ∧ ∀ᶠ n in atTop, x n=k := by
  have hc := Metric.tendsto_nhds.mp h (1/3) (by norm_num)
  obtain ⟨n,hn⟩ := hc.exists
  have he : ∀ᶠ m in atTop, x m=x n := by
    filter_upwards [hc] with m hm
    rw [Real.dist_eq,abs_lt] at hn hm
    rcases lt_trichotomy (x m) (x n) with hl | he | hr
    · have ha : (x m:ℝ)+1 ≤ (x n:ℝ) := by exact_mod_cast hl
      linarith
    · exact he
    · have ha : (x n:ℝ)+1 ≤ (x m:ℝ) := by exact_mod_cast hr
      linarith
  refine ⟨x n,?_,he⟩
  have ht : Tendsto (fun m => (x m:ℝ)) atTop (𝓝 (x n:ℝ)) :=
    tendsto_const_nhds.congr' (he.mono fun m hm => by simp only [hm])
  exact tendsto_nhds_unique ht h

end A372983.General
