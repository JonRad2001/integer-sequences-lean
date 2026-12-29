import A372983Tail
import A372983Law

/-!
Unabhaengige Aussagenkontrolle zu den Familienresultaten.

Die Zahlenfolge, die Startklasse, die Fortsetzungen und die Haeufigkeiten sind
hier noch einmal elementar definiert, ohne Zustaende, Spitzen oder `tally`.
Alle Schwellen sind als kleinste Elemente (IsLeast) formuliert. Die Beweise
greifen nur auf die Endsaetze aus Astra zurueck. Eine versteckte Voraussetzung
oder ein vertauschter Quantor in den Endsaetzen wuerde hier auffallen.
-/

namespace A372983.Distribution

open A372983 A372983.Family

/-- Startwerte x,y,z an den Stellen 1,2,3. Der Wert an 0 ist ohne Bedeutung. -/
def seq (x y z : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => x
  | 2 => y
  | 3 => z
  | n+4 => (seq x y z (n+3) + seq x y z (n+2) + (n+4)) / (seq x y z (n+1) + 1)

/-- Bedingung (1) aus dem Text. -/
def Zul (x y z : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ min x z ≤ y ∧ y ≤ x * z

theorem zul_steigend {x y z : ℕ} (hx : 1 ≤ x) (h : x ≤ y) (k : y ≤ z) : Zul x y z :=
  ⟨hx, by omega, by omega, by omega, k.trans (Nat.le_mul_of_pos_left z hx)⟩

theorem zul_fallend {x y z : ℕ} (hz : 1 ≤ z) (h : z ≤ y) (k : y ≤ x) : Zul x y z :=
  ⟨by omega, by omega, hz, by omega, k.trans (Nat.le_mul_of_pos_right x hz)⟩

theorem seq_rec (x y z : ℕ) : Rec (seq x y z) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
  rw [seq]
  rfl

theorem seq_starts {x y z : ℕ} (h : Zul x y z) : Starts (seq x y z) := h

/-- Jede Loesung ist durch ihre drei Startwerte bestimmt. -/
theorem seq_eindeutig {f : ℕ → ℕ} (hf : Rec f) (n : ℕ) (hn : 1 ≤ n) :
    f n = seq (f 1) (f 2) (f 3) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 4 ≤ n
    · rw [hf n h, seq_rec _ _ _ n h, ih (n-1) (by omega) (by omega),
        ih (n-2) (by omega) (by omega), ih (n-3) (by omega) (by omega)]
    · rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl <;> rfl

theorem seq_build (x y z p : ℕ) : seq x y z = build ⟨x,y,z,p⟩ := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | n+4, ih =>
      rw [seq, build, ih _ (by omega), ih _ (by omega), ih _ (by omega)]

/-- Die acht Zeugen aus der Tabelle in Abschnitt 4. -/
def zeuge : Fin 8 → ℕ × ℕ × ℕ
  | 0 => (1,1,1)
  | 1 => (1,1,5)
  | 2 => (1,1,2)
  | 3 => (1,1,11)
  | 4 => (1,5,5)
  | 5 => (1,7,8)
  | 6 => (1,2,8)
  | 7 => (4,4,5)

def typ (i : Fin 8) : ℕ → ℕ := seq (zeuge i).1 (zeuge i).2.1 (zeuge i).2.2

theorem zeuge_zul : ∀ i : Fin 8, Zul (zeuge i).1 (zeuge i).2.1 (zeuge i).2.2 ∧
    (zeuge i).1 ≤ (zeuge i).2.1 ∧ (zeuge i).2.1 ≤ (zeuge i).2.2 := by
  unfold Zul
  decide +kernel

theorem typ_build : ∀ i : Fin 8, typ i = build (witness i) := by
  intro i
  fin_cases i <;> exact seq_build _ _ _ _

theorem typ_here (i : Fin 8) : Here (typ i) 0 i := by
  rw [typ_build]
  exact (witness_valid i).2.2.2.2

theorem typ_rec (i : Fin 8) : Rec (typ i) := seq_rec _ _ _

/-- Elementare Form der Klassifikation. Jede zulaessige Folge stimmt ab 551
mit genau einer der acht konkreten Folgen ueberein. -/
theorem acht {x y z : ℕ} (h : Zul x y z) :
    ∃! i : Fin 8, ∀ n, 551 ≤ n → seq x y z n = typ i n := by
  obtain ⟨i, hi⟩ := entry (seq_rec x y z) (seq_starts h)
  refine ⟨i, same_from_551 (seq_rec _ _ _) (typ_rec i) (seq_starts h)
    (seq_starts (zeuge_zul i).1) hi (typ_here i), ?_⟩
  intro j hj
  exact ((eventual_iff (seq_rec x y z) (typ_rec j) hi (typ_here j)).mp ⟨551, hj⟩).symm

/-- Menge der Fortsetzungen ab Index N. -/
def Forts (N : ℕ) : Set (ℕ → ℕ) :=
  {t | ∃ x y z, Zul x y z ∧ ∀ k, t k = seq x y z (N+k)}

theorem typ_verschieden {N : ℕ} {i j : Fin 8} (h : ∀ k, typ i (N+k) = typ j (N+k)) :
    i = j := by
  refine (eventual_iff (typ_rec i) (typ_rec j) (typ_here i) (typ_here j)).mp ⟨N, ?_⟩
  intro n hn
  have := h (n-N)
  rwa [show N+(n-N) = n by omega] at this

theorem forts_acht {N : ℕ} (hN : 551 ≤ N) : (Forts N).encard = 8 := by
  have inj : Function.Injective (fun i : Fin 8 => fun k => typ i (N+k)) :=
    fun i j h => typ_verschieden (fun k => congrFun h k)
  have he : Forts N = Set.range (fun i : Fin 8 => fun k => typ i (N+k)) := by
    ext t
    constructor
    · rintro ⟨x,y,z,h,ht⟩
      obtain ⟨i,hi,_⟩ := acht h
      exact ⟨i, funext fun k => ((ht k).trans (hi _ (by omega))).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,_,_,(zeuge_zul i).1,fun _ => rfl⟩
  rw [he, ← Set.image_univ, inj.encard_image, Set.encard_univ]
  simp

/-- Die neunte Folge: gleiche Fortsetzung ab 551, aber anderer Wert bei 550. -/
def neun : Option (Fin 8) → ℕ → ℕ
  | none => seq 5 6 11
  | some i => typ i

theorem neunte_here : Here (seq 5 6 11) 0 0 := by
  rw [seq_build 5 6 11 0]
  have hc : Attached (build ⟨5,6,11,0⟩) 4 ⟨5,6,11,0⟩ := build_initial _ (by decide)
  refine (advance_attached (build_rec _) (by decide) hc 572).weaken ?_
  set_option maxRecDepth 5000 in decide +kernel

theorem bei_550 : seq 5 6 11 550 = 25 ∧ typ 0 550 = 24 := by
  constructor
  · rw [seq_build 5 6 11 0, show 550 = 4+546 by decide, build_eval _ (by decide)]
    set_option maxRecDepth 5000 in decide +kernel
  · rw [typ_build, show 550 = 4+546 by decide, build_eval _ (by decide)]
    set_option maxRecDepth 5000 in decide +kernel

theorem neun_inj {N : ℕ} (hN : N ≤ 550) :
    Function.Injective (fun i : Option (Fin 8) => fun k => neun i (N+k)) := by
  have cross : ∀ i : Fin 8, (fun k => neun none (N+k)) ≠ (fun k => neun (some i) (N+k)) := by
    intro i h
    have hi : (0 : Fin 8) = i := by
      refine (eventual_iff (seq_rec 5 6 11) (typ_rec i) neunte_here (typ_here i)).mp ⟨N,?_⟩
      intro n hn
      have := congrFun h (n-N)
      simpa only [neun, show N+(n-N) = n by omega] using this
    subst i
    have := congrFun h (550-N)
    simp only [neun, show N+(550-N) = 550 by omega, bei_550.1, bei_550.2] at this
    omega
  intro i j h
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · exact absurd h (cross j)
  · exact absurd h.symm (cross i)
  · exact congrArg some (typ_verschieden (fun k => congrFun h k))

theorem forts_neun {N : ℕ} (hN : N ≤ 550) : 9 ≤ (Forts N).encard := by
  have hs : Set.range (fun i : Option (Fin 8) => fun k => neun i (N+k)) ⊆ Forts N := by
    rintro _ ⟨i,rfl⟩
    rcases i with _ | i
    · exact ⟨5,6,11,zul_steigend (by decide) (by decide) (by decide),fun _ => rfl⟩
    · exact ⟨_,_,_,(zeuge_zul i).1,fun _ => rfl⟩
  refine le_trans (le_of_eq ?_) (Set.encard_le_encard hs)
  rw [← Set.image_univ, (neun_inj hN).encard_image, Set.encard_univ]
  simp

/-- 551 ist die kleinste Stelle, ab der es genau acht Fortsetzungen gibt. -/
theorem stelle_551 : IsLeast {N : ℕ | (Forts N).encard = 8} 551 := by
  refine ⟨forts_acht le_rfl, ?_⟩
  intro N hN
  by_contra h
  have h9 := forts_neun (N:=N) (by omega)
  rw [show (Forts N).encard = 8 from hN] at h9
  exact absurd h9 (by decide)





end A372983.Distribution
