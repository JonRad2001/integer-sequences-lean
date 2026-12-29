import A372983Class

/-!
Haeufigkeiten der ganzzahligen Abweichung, elementar gezaehlt mit
Finset.card und Differenzen in den ganzen Zahlen, fuer jede ganze Zahl e.
-/

namespace A372983.Distribution
open A372983 A372983.Family Filter Topology

/-- Zahl der Stellen 1 bis N mit Abweichung genau e. -/
def anzahl (f : ℕ → ℕ) (e : ℤ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => (f n : ℤ) - (Nat.sqrt n : ℤ) = e)).card

/-- Zaehler der Grenzhaeufigkeiten aus der Tabelle in Abschnitt 5, sonst null. -/
def Q (i : Fin 8) (e : ℤ) : ℕ :=
  let zeile : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    if i.val < 4 then (9,39,75,85,55,22,3)
    else if i.val < 6 then (8,44,72,80,58,24,2)
    else if i.val = 6 then (4,44,68,100,48,24,0)
    else (8,36,80,84,56,24,0)
  if e = -2 then zeile.1
  else if e = -1 then zeile.2.1
  else if e = 0 then zeile.2.2.1
  else if e = 1 then zeile.2.2.2.1
  else if e = 2 then zeile.2.2.2.2.1
  else if e = 3 then zeile.2.2.2.2.2.1
  else if e = 4 then zeile.2.2.2.2.2.2
  else 0

theorem anzahl_tally (f : ℕ → ℕ) (k N : ℕ) : anzahl f ((k:ℤ)-2) N = tally f k (N+1) := by
  induction N with
  | zero => simp [anzahl, tally]
  | succ N ih =>
    rw [tally, ← ih, anzahl, anzahl, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.filter_insert]
    by_cases h : (f (N+1) : ℤ) - (Nat.sqrt (N+1) : ℤ) = (k:ℤ)-2
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), Nat.add_zero]

theorem Q_weight : ∀ i : Fin 8, ∀ k : Fin 7, Q i ((k.val:ℤ)-2) = weight i k := by
  decide +kernel

theorem Q_summe : ∀ i : Fin 8, ∑ k : Fin 7, Q i ((k.val:ℤ)-2) = 288 := by decide +kernel

/-- Mittelwert der ganzzahligen Abweichung: Summe e*Q(e) = 216 = (3/4)*288. -/
theorem Q_mittel : ∀ i : Fin 8, ∑ k : Fin 7, ((k.val:ℤ)-2) * (Q i ((k.val:ℤ)-2) : ℤ) = 216 := by
  decide +kernel

theorem aussen_beschraenkt {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i)
    {e : ℤ} (he : e < -2 ∨ 4 < e) (N : ℕ) : anzahl f e N ≤ 575 := by
  unfold anzahl
  calc
    _ ≤ (Finset.Icc 1 575).card := by
      apply Finset.card_le_card
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      by_contra hc
      obtain ⟨h1,h2,_⟩ := safe_from_phase hr hi (n:=n) (by omega)
      omega
    _ = 575 := by simp

theorem grenzwert {f : ℕ → ℕ} (hr : Rec f) {i : Fin 8} (hi : Here f 0 i) (e : ℤ) :
    Tendsto (fun N : ℕ => (anzahl f e N : ℝ)/N) atTop (𝓝 ((Q i e : ℝ)/288)) := by
  by_cases he : -2 ≤ e ∧ e ≤ 4
  · obtain ⟨k, hk⟩ : ∃ k : Fin 7, e = (k.val:ℤ)-2 := ⟨⟨(e+2).toNat, by omega⟩, by simp; omega⟩
    subst hk
    rw [Q_weight]
    simp only [anzahl_tally]
    exact limiting_frequency hr hi k
  · have hq : Q i e = 0 := by
      unfold Q
      simp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hq, Nat.cast_zero, zero_div]
    refine squeeze_zero (fun N => by positivity) (fun N => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (575:ℝ))
    have := aussen_beschraenkt hr hi (e:=e) (by omega) N
    gcongr
    exact_mod_cast this

/-- Vollstaendige elementare Form: genau ein Typ, und dieser Typ bestimmt die
Grenzhaeufigkeit jeder ganzzahligen Abweichung. -/
theorem familiengesetz {x y z : ℕ} (h : Zul x y z) :
    ∃! i : Fin 8, (∀ n, 551 ≤ n → seq x y z n = typ i n) ∧
      ∀ e : ℤ, Tendsto (fun N : ℕ => (anzahl (seq x y z) e N : ℝ)/N) atTop
        (𝓝 ((Q i e : ℝ)/288)) := by
  obtain ⟨i, hi⟩ := entry (seq_rec x y z) (seq_starts h)
  obtain ⟨j, hj, hju⟩ := acht h
  have hij : i = j := (eventual_iff (seq_rec x y z) (typ_rec j) hi (typ_here j)).mp ⟨551, hj⟩
  subst hij
  exact ⟨i, ⟨hj, grenzwert (seq_rec x y z) hi⟩, fun k hk => hju k hk.1⟩

/-- Die Quadratwurzel als Groessenordnung fuer die ganze Klasse. -/
theorem wurzel {x y z : ℕ} (h : Zul x y z) :
    Tendsto (fun n : ℕ => (seq x y z n : ℝ)/√(n:ℝ)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds.div_atTop hs (a:=(4:ℝ))).const_sub 1
  have hu := (tendsto_const_nhds.div_atTop hs (a:=(4:ℝ))).const_add 1
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 196] with n hn <;>
    obtain ⟨_,h1,h2⟩ := sharp_uniform (seq_rec x y z) (seq_starts h) n <;>
    have hp : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega)) <;>
    have h1' : ((Nat.sqrt n : ℕ):ℝ) ≤ (seq x y z n : ℝ)+2 := by exact_mod_cast h1 (by omega)
  · have := Real.real_sqrt_le_nat_sqrt_succ (a:=n)
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  · have h2' : (seq x y z n : ℝ) ≤ ((Nat.sqrt n : ℕ):ℝ)+4 := by exact_mod_cast h2 hn
    have := Real.nat_sqrt_le_real_sqrt (a:=n)
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

/-- Zuordnung der drei OEIS-Folgen mit dieser Rekursion. -/
theorem oeis_typen :
    (∀ n, 551 ≤ n → seq 1 2 4 n = typ 1 n) ∧ (∀ n, 551 ≤ n → seq 1 2 3 n = typ 1 n) ∧
    (∀ n, 551 ≤ n → seq 1 3 4 n = typ 2 n) := by
  have go : ∀ (s : State) (i : Fin 8), s.peak = 0 → Zul s.x s.y s.z →
      (let e := advance 572 4 s
       e.x=(phase i).x ∧ e.y=(phase i).y ∧ e.z=(phase i).z ∧ (phase i).peak ≤ e.peak) →
      ∀ n, 551 ≤ n → seq s.x s.y s.z n = typ i n := by
    intro s i hp hz he
    have ha : Attached (seq s.x s.y s.z) 4 s := by
      rw [seq_build s.x s.y s.z s.peak]
      exact build_initial s (by omega)
    have hh : Here (seq s.x s.y s.z) 0 i :=
      (advance_attached (seq_rec _ _ _) (by decide) ha 572).weaken he
    exact same_from_551 (seq_rec _ _ _) (typ_rec i) (seq_starts hz)
      (seq_starts (zeuge_zul i).1) hh (typ_here i)
  refine ⟨go ⟨1,2,4,0⟩ 1 rfl (by unfold Zul; decide) ?_, go ⟨1,2,3,0⟩ 1 rfl (by unfold Zul; decide) ?_,
    go ⟨1,3,4,0⟩ 2 rfl (by unfold Zul; decide) ?_⟩ <;>
  set_option maxRecDepth 5000 in decide +kernel





end A372983.Distribution
