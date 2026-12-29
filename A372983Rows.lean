import A372983Core

/-!
A finite certificate for 46 rows. Each number in the table is a guess
checked by Lean from the recursion. The data can be regenerated using
python -B test372983.py --lean-data. They need no external oracle.
-/

namespace A372983

private def base : ℕ → State
  | 2 => ⟨1, 2, 4, 4⟩
  | 3 => ⟨3, 2, 2, 5⟩
  | 4 => ⟨4, 3, 3, 6⟩
  | 5 => ⟨4, 6, 8, 8⟩
  | 6 => ⟨5, 4, 5, 9⟩
  | 7 => ⟨6, 6, 6, 9⟩
  | 8 => ⟨8, 9, 11, 11⟩
  | 9 => ⟨8, 8, 8, 12⟩
  | 10 => ⟨9, 9, 10, 12⟩
  | 11 => ⟨11, 12, 11, 12⟩
  | 12 => ⟨13, 11, 12, 13⟩
  | 13 => ⟨13, 13, 12, 15⟩
  | 14 => ⟨13, 13, 14, 15⟩
  | 15 => ⟨16, 16, 14, 17⟩
  | 16 => ⟨17, 16, 16, 17⟩
  | 17 => ⟨17, 17, 17, 17⟩
  | 18 => ⟨19, 20, 18, 20⟩
  | 19 => ⟨22, 20, 20, 22⟩
  | 20 => ⟨19, 20, 18, 23⟩
  | 21 => ⟨23, 21, 23, 23⟩
  | 22 => ⟨22, 25, 21, 25⟩
  | 23 => ⟨24, 22, 24, 26⟩
  | 24 => ⟨24, 24, 23, 26⟩
  | 25 => ⟨26, 25, 25, 26⟩
  | 26 => ⟨25, 26, 27, 27⟩
  | 27 => ⟨27, 26, 26, 28⟩
  | 28 => ⟨28, 27, 27, 30⟩
  | 29 => ⟨28, 30, 32, 32⟩
  | 30 => ⟨29, 28, 29, 33⟩
  | 31 => ⟨30, 30, 30, 33⟩
  | 32 => ⟨32, 33, 35, 35⟩
  | 33 => ⟨32, 32, 32, 36⟩
  | 34 => ⟨33, 33, 34, 36⟩
  | 35 => ⟨35, 36, 35, 36⟩
  | 36 => ⟨37, 35, 36, 37⟩
  | 37 => ⟨37, 37, 36, 39⟩
  | 38 => ⟨37, 37, 38, 39⟩
  | 39 => ⟨40, 40, 38, 41⟩
  | 40 => ⟨41, 40, 40, 41⟩
  | 41 => ⟨41, 41, 41, 41⟩
  | 42 => ⟨43, 44, 42, 44⟩
  | 43 => ⟨46, 44, 44, 46⟩
  | 44 => ⟨43, 44, 42, 47⟩
  | 45 => ⟨47, 45, 47, 47⟩
  | 46 => ⟨46, 49, 45, 49⟩
  | 47 => ⟨48, 46, 48, 50⟩
  | 48 => ⟨48, 48, 47, 50⟩
  | _ => ⟨0, 0, 0, 0⟩

private def loopA : ℕ → State
  | 24 => ⟨25, 25, 23, 26⟩
  | 25 => ⟨26, 25, 25, 26⟩
  | 26 => ⟨25, 26, 27, 28⟩
  | 27 => ⟨28, 26, 26, 29⟩
  | 28 => ⟨29, 27, 27, 30⟩
  | 29 => ⟨28, 30, 32, 32⟩
  | 30 => ⟨30, 28, 29, 33⟩
  | 31 => ⟨31, 30, 30, 33⟩
  | 32 => ⟨32, 33, 35, 35⟩
  | 33 => ⟨33, 32, 32, 36⟩
  | 34 => ⟨34, 33, 34, 36⟩
  | 35 => ⟨35, 36, 35, 36⟩
  | 36 => ⟨38, 35, 36, 38⟩
  | 37 => ⟨38, 38, 36, 39⟩
  | 38 => ⟨38, 37, 38, 40⟩
  | 39 => ⟨40, 40, 38, 41⟩
  | 40 => ⟨41, 40, 40, 41⟩
  | 41 => ⟨42, 41, 41, 42⟩
  | 42 => ⟨43, 44, 42, 44⟩
  | 43 => ⟨46, 44, 44, 46⟩
  | 44 => ⟨44, 45, 42, 47⟩
  | 45 => ⟨47, 45, 47, 47⟩
  | 46 => ⟨46, 49, 45, 49⟩
  | 47 => ⟨48, 46, 48, 50⟩
  | _ => ⟨0, 0, 0, 0⟩

private def loopB : ℕ → State
  | 24 => ⟨26, 26, 24, 26⟩
  | 25 => ⟨26, 25, 25, 27⟩
  | 26 => ⟨27, 28, 28, 28⟩
  | 27 => ⟨27, 29, 30, 30⟩
  | 28 => ⟨30, 31, 30, 31⟩
  | 29 => ⟨28, 28, 30, 32⟩
  | 30 => ⟨32, 29, 29, 33⟩
  | 31 => ⟨30, 30, 32, 34⟩
  | 32 => ⟨36, 34, 34, 36⟩
  | 33 => ⟨34, 35, 36, 36⟩
  | 34 => ⟨36, 35, 35, 36⟩
  | 35 => ⟨37, 35, 36, 37⟩
  | 36 => ⟨39, 37, 37, 39⟩
  | 37 => ⟨39, 38, 37, 39⟩
  | 38 => ⟨38, 39, 41, 41⟩
  | 39 => ⟨39, 39, 41, 41⟩
  | 40 => ⟨41, 41, 41, 41⟩
  | 41 => ⟨43, 43, 41, 43⟩
  | 42 => ⟨43, 45, 43, 45⟩
  | 43 => ⟨45, 46, 41, 47⟩
  | 44 => ⟨43, 45, 44, 47⟩
  | 45 => ⟨44, 46, 44, 48⟩
  | 46 => ⟨44, 48, 46, 50⟩
  | 47 => ⟨48, 48, 47, 50⟩
  | _ => ⟨0, 0, 0, 0⟩

private def certificate (m : ℕ) : Bool :=
  if m < 24 then
    check m 3 3 (base (m+1)) (2*m+1) 0 (base m)
  else
    check m 0 0 (loopA m) 6 0 (base m) &&
    check m 0 1 (loopA m) 6 6 (loopA m) &&
    check m 1 1 (loopB m) (m-6) 12 (loopA m) &&
    check m 1 2 (loopB m) 6 (m+6) (loopB m) &&
    check m 2 2 (base (m+1)) (m-11) (m+12) (loopB m)

private theorem checked : ∀ i : Fin 46, certificate (i.val+2) = true := by
  decide +kernel

private theorem finite_check {m : ℕ} (hm : 2 ≤ m) (hu : m ≤ 47) : certificate m = true := by
  have hc := checked ⟨m-2, by omega⟩
  change certificate (m-2+2) = true at hc
  rwa [show m-2+2 = m by omega] at hc


/-- The extra d places in each half are copies of a six-step cycle. -/
private theorem lifted_row {m : ℕ} (hm : 24 ≤ m) (hu : m ≤ 47) (d : ℕ) (hd : 6 ∣ d) :
    Run (m+d) ((m+d)^2) (2*(m+d)+1) ((base m).shift d) ((base (m+1)).shift d) := by
  have h2 : 2 ≤ m := by omega
  have hc := finite_check h2 hu
  simp only [certificate, if_neg (show ¬m<24 by omega), Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,he⟩,hf⟩ := hc
  have r1 := lift_check (d:=d) (h:=0) h2 (Or.inl (by decide)) (by omega) (by omega) ha
  have r2 := repeat_six h2 (by decide) hd hb
  have r3 := lift_check (d:=d) (h:=d) h2 (Or.inl (by decide)) (by omega) (by omega) hc
  have r4 := repeat_six h2 (by decide) hd he
  have r5 := lift_check (d:=d) (h:=2*d) h2 (Or.inl (by decide)) (by omega) (by omega) hf
  let z := (m+d)^2
  rw [show (m+d)^2+(0+0)=z by rfl] at r1
  rw [show (m+d)^2+(6+0*d) = z+6 by unfold z; omega] at r2
  rw [show (m+d)^2+(12+d) = z+6+(6+d) by unfold z; omega] at r3
  rw [show (m+d)^2+(m+6+1*d) = z+6+(6+d)+(m-6) by unfold z; omega] at r4
  rw [show (m+d)^2+(m+12+2*d) = z+6+(6+d)+(m-6)+(6+d) by unfold z; omega] at r5
  have all := r1.join (r2.join (r3.join (r4.join r5)))
  rw [show 6+((6+d)+((m-6)+((6+d)+(m-11)))) = 2*(m+d)+1 by omega] at all
  exact all

/-- Rows from 24 on are determined by their residue modulo 24. -/
private def representative (m : ℕ) : ℕ := if m < 24 then m else 24 + m%24

private def start (m : ℕ) : State :=
  (base (representative m)).shift (m - representative m)

private theorem next_start (m : ℕ) :
    start (m+1) = (base (representative m+1)).shift (m - representative m) := by
  have ht : representative m ≤ m := by unfold representative; split <;> omega
  have h : representative (m+1) = representative m+1 ∨
      (representative m = 47 ∧ representative (m+1) = 24) := by
    unfold representative
    split_ifs <;> omega
  unfold start
  rcases h with h | ⟨h,h'⟩
  · rw [h, show m+1-(representative m+1) = m-representative m by omega]
  · have wrap : base 48 = (base 24).shift 24 := by decide
    rw [h, h', show 47+1=48 by decide, wrap, State.shift_twice,
      show m+1-24=24+(m-47) by omega]

private theorem row (m : ℕ) (hm : 2 ≤ m) :
    Run m (m^2) (2*m+1) (start m) (start (m+1)) := by
  rw [next_start]
  by_cases h : m < 24
  · have hc := finite_check hm (by omega)
    rw [certificate, if_pos h] at hc
    have hh := lift_check (d:=0) (h:=0) hm (Or.inr rfl) (by omega) (by omega) hc
    have he : representative m = m := if_pos h
    simpa only [start, he, Nat.sub_self, State.shift_zero, Nat.add_zero] using hh
  · have ht : 24 ≤ representative m ∧ representative m ≤ 47 ∧
        representative m ≤ m ∧ 6 ∣ m - representative m := by
      unfold representative
      rw [if_neg h]
      omega
    have hh := lifted_row ht.1 ht.2.1 (m-representative m) ht.2.2.2
    rw [show representative m + (m - representative m) = m by omega] at hh
    exact hh

private theorem boundary (m : ℕ) (hm : 2 ≤ m) : before (m^2) = start m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show (m+1)^2=m^2+(2*m+1) by ring]
    exact (row m hm ih).1

theorem row_good (m n : ℕ) (hm : 2 ≤ m) (hl : m^2 ≤ n) (hu : n < (m+1)^2) : Good m n := by
  rw [show (m+1)^2=m^2+(2*m+1) by ring] at hu
  exact (row m hm (boundary m hm)).2 n hl hu

/-- A stronger statement than mere boundedness. At the square boundaries,
all three preceding values and the record are translated by exactly 24. -/
theorem boundary_period (m : ℕ) (hm : 24 ≤ m) :
    before ((m+24)^2) = (before (m^2)).shift 24 := by
  rw [boundary _ (by omega), boundary _ (by omega)]
  have he : representative (m+24) = representative m := by
    unfold representative
    split_ifs <;> omega
  have ht : representative m ≤ m := by unfold representative; split <;> omega
  unfold start
  rw [he, State.shift_twice, show m+24-representative m=m-representative m+24 by omega]

#print axioms row_good
#print axioms boundary_period

theorem boundary_extend (m k : ℕ) (hm : 24 ≤ m) :
    before ((m+24*k)^2) = (before (m^2)).shift (24*k) := by
  induction k with
  | zero => simp [State.shift_zero]
  | succ k ih =>
    rw [show m+24*(k+1)=m+24*k+24 by omega, boundary_period _ (by omega), ih,
      State.shift_twice, show 24*k+24=24*(k+1) by omega]

theorem state29 : before (29^2) = ⟨28,30,32,32⟩ := by
  rw [boundary _ (by decide)]
  decide

theorem state43 : before (43^2) = ⟨46,44,44,46⟩ := by
  rw [boundary _ (by decide)]
  decide

#print axioms boundary_extend

end A372983
