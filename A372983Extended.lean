import A372983Criteria
import Mathlib.Tactic.IntervalCases

/-!
Staerkere Fassung ohne neues Zertifikat. Astras Endsaetze brauchen von den
Startwerten nur a6 <= 6 und a7 <= 17. Das gilt schon fuer
  min(x,z) <= 11*y  und  y <= 7*x*z.
Die Schwellen 41, 175, 196 und 551 bleiben dieselben und bleiben optimal,
weil alle Gegenbeispiele in der engeren Klasse liegen.
-/

namespace A372983.Distribution
open A372983 A372983.Family

def Weit (x y z : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ min x z ≤ 11*y ∧ y ≤ 7*(x*z)

theorem zul_weit {x y z : ℕ} (h : Zul x y z) : Weit x y z := by
  obtain ⟨hx,hy,hz,hl,hu⟩ := h
  exact ⟨hx,hy,hz,by omega,by omega⟩

theorem fuenf {x y z a b c d : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hl : min x z ≤ 11*y) (hu : y ≤ 7*(x*z))
    (ha : a=(y+z+4)/(x+1)) (hb : b=(z+a+5)/(y+1)) (hc : c=(a+b+6)/(z+1))
    (hd : d=(b+c+7)/(a+1)) : c ≤ 6 ∧ d ≤ 17 := by
  have a1 : a*(x+1) ≤ y+z+4 := by rw [ha]; exact Nat.div_mul_le_self _ _
  have a2 : y+z+4 < (a+1)*(x+1) := by
    rw [ha, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (by omega)
  have b1 : b*(y+1) ≤ z+a+5 := by rw [hb]; exact Nat.div_mul_le_self _ _
  have c1 : c*(z+1) ≤ a+b+6 := by rw [hc]; exact Nat.div_mul_le_self _ _
  have d1 : d*(a+1) ≤ b+c+7 := by rw [hd]; exact Nat.div_mul_le_self _ _
  clear ha hb hc hd
  have az : a < 7*z := by
    by_contra! h
    have := Nat.mul_le_mul_right (x+1) h
    nlinarith
  have a3 : a*2 ≤ a*(x+1) := Nat.mul_le_mul_left a (by omega)
  have b3 : b*2 ≤ b*(y+1) := Nat.mul_le_mul_left b (by omega)
  have ab : a+b ≤ 7*z := by
    by_cases h2 : b < 2
    · omega
    have b4 : 2*(y+1) ≤ b*(y+1) := Nat.mul_le_mul_right _ (by omega)
    by_cases h1 : 2 ≤ z
    · omega
    by_cases h4 : 3 ≤ y
    · have b5 : b*4 ≤ b*(y+1) := Nat.mul_le_mul_left b (by omega)
      omega
    · omega
  have hc6 : c ≤ 6 := by
    by_contra! h
    have := Nat.mul_le_mul_right (z+1) (show 7 ≤ c by omega)
    omega
  refine ⟨hc6, ?_⟩
  have bmax : b < 11*(a+1) := by
    by_contra! h
    have := Nat.mul_le_mul_right (y+1) h
    rcases min_le_iff.mp hl with h' | h'
    · have := Nat.mul_le_mul_left (a+1) (show x+1 ≤ 11*y+1 by omega)
      nlinarith
    · nlinarith [Nat.zero_le (a*y)]
  by_contra! hd
  have d2 := Nat.mul_le_mul_right (a+1) (show 18 ≤ d by omega)
  have a0 : a = 0 := by omega
  subst a0
  have hb' : b ≤ 10 := by omega
  have hz' : b+c ≥ 11 := by omega
  have hx' : 10 ≤ b → 11*y < x := by
    intro h
    have := Nat.mul_le_mul_right (y+1) h
    interval_cases c <;> omega
  interval_cases c <;> interval_cases b <;> omega

theorem kasten {x y z : ℕ} (h : Weit x y z) : seq x y z 6 ≤ 6 ∧ seq x y z 7 ≤ 17 := by
  obtain ⟨hx,hy,hz,hl,hu⟩ := h
  exact fuenf hx hy hz hl hu (ordered (seq_rec x y z) 0) (ordered (seq_rec x y z) 1)
    (ordered (seq_rec x y z) 2) (ordered (seq_rec x y z) 3)

theorem fenster17 {f : ℕ → ℕ} (hr : Rec f) (hc : f 6 ≤ 6) (hd : f 7 ≤ 17) : MemberAt f 17 B17 := by
  have he : f 8 ≤ f 6 + f 7 + 8 := (ordered hr 4).le.trans (Nat.div_le_self _ _)
  have ha : Attached f 9 ⟨f 6,f 7,f 8,0⟩ := ⟨rfl,rfl,rfl,1,by decide,by decide,Nat.zero_le _⟩
  have h17 : AtCheckpoint f 17 B17 := ready_ok hr (by decide) ha
    (reach17 ⟨f 6,Nat.lt_succ_of_le hc⟩ ⟨f 7,Nat.lt_succ_of_le hd⟩
      ⟨f 8,by change f 8 < f 6+f 7+9; omega⟩)
  obtain ⟨k,hk,h⟩ := h17
  have hu' : k < 1000000 := of_decide_eq_true (List.all_eq_true.mp first17 k hk)
  refine ⟨k,hk,h.weaken ?_⟩
  exact ⟨show k/10000=k/10000%100 by omega, rfl, rfl, show k/1000000 ≤ 0 by omega⟩

/-- Alle drei Schranken, allein aus a6 <= 6 und a7 <= 17. -/
theorem scharf_kasten {f : ℕ → ℕ} (hr : Rec f) (hc : f 6 ≤ 6) (hd : f 7 ≤ 17) (n : ℕ) :
    SharpAt f n := by
  by_cases h : 576 ≤ n
  · have he : f 8 ≤ f 6 + f 7 + 8 := (ordered hr 4).le.trans (Nat.div_le_self _ _)
    obtain ⟨i,hi⟩ := enter_box hr hc hd (by omega)
    obtain ⟨hl,hu,hp⟩ := safe_from_phase hr (show Here f 0 i from hi) h
    exact ⟨fun _ => hp,fun _ => hl,fun _ => hu⟩
  obtain ⟨hb,h0⟩ := audit_list_ok hr (by decide) (fenster17 hr hc hd) audit100
  obtain ⟨hc,h1⟩ := audit_list_ok hr (by decide) hb audit196
  obtain ⟨hd,h2⟩ := audit_list_ok hr (by decide) hc audit324
  obtain ⟨_,h3⟩ := audit_list_ok hr (by decide) hd audit576
  by_cases h' : n < 17
  · exact ⟨by omega,by omega,by omega⟩
  by_cases h' : n < 100
  · exact h0 n (by omega) h'
  by_cases h' : n < 196
  · exact h1 n (by omega) h'
  by_cases h' : n < 324
  · exact h2 n (by omega) h'
  exact h3 n (by omega) (by omega)

/-- Die acht Fortsetzungen ab 551, allein aus a6 <= 6 und a7 <= 17. -/
theorem acht_kasten {f : ℕ → ℕ} (hr : Rec f) (hc : f 6 ≤ 6) (hd : f 7 ≤ 17) :
    ∃! i : Fin 8, ∀ n, 551 ≤ n → f n = typ i n := by
  obtain ⟨hb,_⟩ := audit_list_ok hr (by decide) (fenster17 hr hc hd) audit100
  obtain ⟨hc,_⟩ := audit_list_ok hr (by decide) hb audit196
  obtain ⟨⟨k,hk,hx⟩,_⟩ := audit_list_ok hr (by decide) hc audit324
  have ht := List.all_eq_true.mp signatureTest_all k hk
  simp only [signatureTest,decide_eq_true_eq] at ht
  obtain ⟨j,hj⟩ := ht
  have ha : Attached f 554 (signature j) :=
    (advance_attached hr (by decide) hx 230).weaken hj
  have he : Here f 0 j := (advance_attached hr (by decide) ha 22).weaken (signatureEnd j)
  have hb : Attached (typ j) 554 (signature j) :=
    signature_valid (typ_rec j) (seq_starts (zeuge_zul j).1) (typ_here j)
  have gleich : ∀ n, 551 ≤ n → f n = typ j n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : 554 ≤ n
      · rw [hr n (by omega), typ_rec j n (by omega), ih (n-1) (by omega) (by omega),
          ih (n-2) (by omega) (by omega), ih (n-3) (by omega) (by omega)]
      rcases (show n = 551 ∨ n = 552 ∨ n = 553 by omega) with rfl | rfl | rfl
      · exact ha.1.trans hb.1.symm
      · exact ha.2.1.trans hb.2.1.symm
      · exact ha.2.2.1.trans hb.2.2.1.symm
  refine ⟨j, gleich, fun i hi => ?_⟩
  exact ((eventual_iff hr (typ_rec i) he (typ_here i)).mp ⟨551, hi⟩).symm

/-- Endfassung fuer die groessere Klasse. -/
theorem weit_alles {x y z : ℕ} (h : Weit x y z) :
    (∃! i : Fin 8, ∀ n, 551 ≤ n → seq x y z n = typ i n) ∧
    (∀ n, 41 ≤ n → ∃ k, 1 ≤ k ∧ k < n ∧ seq x y z n ≤ seq x y z k + 1) ∧
    (∀ n, 175 ≤ n → (Nat.sqrt n : ℤ) - 2 ≤ seq x y z n) ∧
    (∀ n, 196 ≤ n → (seq x y z n : ℤ) ≤ Nat.sqrt n + 4) := by
  obtain ⟨hc,hd⟩ := kasten h
  refine ⟨acht_kasten (seq_rec x y z) hc hd, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · exact (scharf_kasten (seq_rec x y z) hc hd n).1 hn
  · have := (scharf_kasten (seq_rec x y z) hc hd n).2.1 hn
    omega
  · have := (scharf_kasten (seq_rec x y z) hc hd n).2.2 hn
    omega

/-- Ausserhalb stimmt die Zahl 551 nicht mehr. (1,991,1) liegt an den Stellen
551 bis 553 bei 22, 26, 24, und das ist keine der acht Fortsetzungen. Auch die
untere Schranke scheitert dort noch bei 175. -/
theorem beispiel_991 : seq 1 991 1 551 = 22 ∧ seq 1 991 1 552 = 26 ∧ seq 1 991 1 553 = 24 ∧
    (seq 1 991 1 175 : ℤ) < Nat.sqrt 175 - 2 ∧
    ∀ i : Fin 8, ∃ n, 551 ≤ n ∧ seq 1 991 1 n ≠ typ i n := by
  have w (l : ℕ) := auswertung ⟨1,991,1,0⟩ (by decide) l
  have e1 : seq 1 991 1 551 = 22 := (w 547).trans
    (by set_option maxRecDepth 5000 in decide +kernel)
  have e2 : seq 1 991 1 552 = 26 := (w 548).trans
    (by set_option maxRecDepth 5000 in decide +kernel)
  have e3 : seq 1 991 1 553 = 24 := (w 549).trans
    (by set_option maxRecDepth 5000 in decide +kernel)
  have e4 : seq 1 991 1 175 = 10 := (w 171).trans (by decide +kernel)
  refine ⟨e1,e2,e3,?_,?_⟩
  · rw [e4, show Nat.sqrt 175 = 13 by decide +kernel]; decide
  intro i
  by_contra! h
  obtain ⟨h1,h2,h3,_⟩ :=
    signature_valid (typ_rec i) (seq_starts (zeuge_zul i).1) (typ_here i)
  rw [← h _ (by decide), e1] at h1
  rw [← h _ (by decide), e2] at h2
  rw [← h _ (by decide), e3] at h3
  have fremd : ∀ i : Fin 8, ¬ (22 = (signature i).x ∧ 26 = (signature i).y ∧
      24 = (signature i).z) := by decide +kernel
  exact fremd i ⟨h1,h2,h3⟩




end A372983.Distribution
