import A372983Entry

/-!
The eight phases over six consecutive square intervals.
The three states of a tile precede the row and its two pumping blocks.
Every entry is checked against the recurrence by the Lean kernel.
-/

namespace A372983.Family

structure Tile where
  start : State
  left : State
  right : State

private def zeroState : State := ⟨0,0,0,0⟩

def tile (i : Fin 8) (r : ℕ) : Tile :=
  match 7*i.val+r with
  | 0 => ⟨⟨25,26,24,26⟩, ⟨25,26,24,26⟩, ⟨25,27,25,27⟩⟩
  | 1 => ⟨⟨28,26,26,28⟩, ⟨28,26,26,28⟩, ⟨27,28,23,29⟩⟩
  | 2 => ⟨⟨25,26,24,29⟩, ⟨26,27,24,29⟩, ⟨25,27,26,29⟩⟩
  | 3 => ⟨⟨29,27,29,29⟩, ⟨29,27,29,29⟩, ⟨26,28,26,30⟩⟩
  | 4 => ⟨⟨28,31,27,31⟩, ⟨28,31,27,31⟩, ⟨26,30,28,32⟩⟩
  | 5 => ⟨⟨30,28,30,32⟩, ⟨30,28,30,32⟩, ⟨30,30,29,32⟩⟩
  | 6 => ⟨⟨30,30,29,32⟩, zeroState, zeroState⟩
  | 7 => ⟨⟨24,24,23,25⟩, ⟨25,25,23,26⟩, ⟨26,26,24,26⟩⟩
  | 8 => ⟨⟨26,25,25,26⟩, ⟨26,25,25,26⟩, ⟨26,25,25,27⟩⟩
  | 9 => ⟨⟨25,26,27,27⟩, ⟨25,26,27,28⟩, ⟨27,28,28,28⟩⟩
  | 10 => ⟨⟨27,26,26,28⟩, ⟨28,26,26,29⟩, ⟨27,29,30,30⟩⟩
  | 11 => ⟨⟨28,27,27,30⟩, ⟨29,27,27,30⟩, ⟨30,31,30,31⟩⟩
  | 12 => ⟨⟨28,30,32,32⟩, ⟨28,30,32,32⟩, ⟨28,28,30,32⟩⟩
  | 13 => ⟨⟨29,28,29,33⟩, zeroState, zeroState⟩
  | 14 => ⟨⟨23,22,23,27⟩, ⟨24,22,23,27⟩, ⟨26,23,23,27⟩⟩
  | 15 => ⟨⟨24,24,24,27⟩, ⟨25,24,24,27⟩, ⟨24,24,26,28⟩⟩
  | 16 => ⟨⟨26,27,29,29⟩, ⟨26,27,29,29⟩, ⟨30,28,28,30⟩⟩
  | 17 => ⟨⟨26,26,26,30⟩, ⟨27,26,26,30⟩, ⟨28,29,30,30⟩⟩
  | 18 => ⟨⟨27,27,28,30⟩, ⟨28,27,28,30⟩, ⟨30,29,29,30⟩⟩
  | 19 => ⟨⟨29,30,29,30⟩, ⟨29,30,29,30⟩, ⟨31,29,30,31⟩⟩
  | 20 => ⟨⟨31,29,30,31⟩, zeroState, zeroState⟩
  | 21 => ⟨⟨25,23,24,25⟩, ⟨26,23,24,26⟩, ⟨27,25,25,27⟩⟩
  | 22 => ⟨⟨25,25,24,27⟩, ⟨26,26,24,27⟩, ⟨27,26,25,27⟩⟩
  | 23 => ⟨⟨25,25,26,27⟩, ⟨26,25,26,28⟩, ⟨26,27,29,29⟩⟩
  | 24 => ⟨⟨28,28,26,29⟩, ⟨28,28,26,29⟩, ⟨27,27,29,29⟩⟩
  | 25 => ⟨⟨29,28,28,29⟩, ⟨29,28,28,29⟩, ⟨29,29,29,29⟩⟩
  | 26 => ⟨⟨29,29,29,29⟩, ⟨30,29,29,30⟩, ⟨31,31,29,31⟩⟩
  | 27 => ⟨⟨31,32,30,32⟩, zeroState, zeroState⟩
  | 28 => ⟨⟨23,23,25,26⟩, ⟨23,23,25,26⟩, ⟨23,23,25,27⟩⟩
  | 29 => ⟨⟨23,25,26,27⟩, ⟨23,25,26,28⟩, ⟨25,26,28,28⟩⟩
  | 30 => ⟨⟨28,28,27,28⟩, ⟨28,28,27,28⟩, ⟨28,27,26,28⟩⟩
  | 31 => ⟨⟨26,27,28,28⟩, ⟨26,27,28,29⟩, ⟨29,28,28,29⟩⟩
  | 32 => ⟨⟨28,28,29,29⟩, ⟨28,28,29,29⟩, ⟨30,29,28,30⟩⟩
  | 33 => ⟨⟨30,30,30,30⟩, ⟨30,30,30,30⟩, ⟨29,30,30,31⟩⟩
  | 34 => ⟨⟨29,30,30,31⟩, zeroState, zeroState⟩
  | 35 => ⟨⟨23,24,24,25⟩, ⟨23,24,24,26⟩, ⟨23,24,24,27⟩⟩
  | 36 => ⟨⟨24,24,26,27⟩, ⟨24,24,26,27⟩, ⟨24,26,27,28⟩⟩
  | 37 => ⟨⟨27,29,27,29⟩, ⟨27,29,27,29⟩, ⟨29,28,24,30⟩⟩
  | 38 => ⟨⟨26,26,28,30⟩, ⟨26,26,28,30⟩, ⟨29,30,29,30⟩⟩
  | 39 => ⟨⟨27,27,29,30⟩, ⟨27,27,29,30⟩, ⟨31,30,29,31⟩⟩
  | 40 => ⟨⟨29,32,31,32⟩, ⟨29,32,31,32⟩, ⟨28,29,31,32⟩⟩
  | 41 => ⟨⟨29,29,31,32⟩, zeroState, zeroState⟩
  | 42 => ⟨⟨23,23,23,26⟩, ⟨24,23,23,26⟩, ⟨25,25,23,27⟩⟩
  | 43 => ⟨⟨25,24,25,27⟩, ⟨26,24,25,27⟩, ⟨24,25,25,28⟩⟩
  | 44 => ⟨⟨25,27,27,28⟩, ⟨25,27,27,28⟩, ⟨27,29,27,29⟩⟩
  | 45 => ⟨⟨27,26,27,29⟩, ⟨28,26,27,29⟩, ⟨27,29,28,29⟩⟩
  | 46 => ⟨⟨27,28,27,29⟩, ⟨28,28,27,30⟩, ⟨29,31,29,31⟩⟩
  | 47 => ⟨⟨29,29,32,32⟩, ⟨29,29,32,32⟩, ⟨28,29,29,32⟩⟩
  | 48 => ⟨⟨29,29,29,32⟩, zeroState, zeroState⟩
  | 49 => ⟨⟨25,24,26,26⟩, ⟨25,24,26,26⟩, ⟨25,24,27,27⟩⟩
  | 50 => ⟨⟨24,28,26,28⟩, ⟨24,28,26,28⟩, ⟨27,26,28,28⟩⟩
  | 51 => ⟨⟨29,26,27,29⟩, ⟨29,27,27,29⟩, ⟨28,25,26,29⟩⟩
  | 52 => ⟨⟨26,28,28,29⟩, ⟨26,28,28,29⟩, ⟨29,28,27,29⟩⟩
  | 53 => ⟨⟨28,29,30,30⟩, ⟨28,29,30,30⟩, ⟨29,27,28,31⟩⟩
  | 54 => ⟨⟨30,30,28,31⟩, ⟨30,30,28,31⟩, ⟨31,30,31,31⟩⟩
  | 55 => ⟨⟨31,30,32,32⟩, zeroState, zeroState⟩
  | _ => ⟨zeroState,zeroState,zeroState⟩

def certified (i : Fin 8) (r : ℕ) : Bool :=
  let m := 24+r
  let s := tile i r
  check m 0 0 s.left 6 0 s.start &&
  check m 0 1 s.left 6 6 s.left &&
  check m 1 1 s.right (m-6) 12 s.left &&
  check m 1 2 s.right 6 (m+6) s.right &&
  check m 2 2 (tile i (r+1)).start (m-11) (m+12) s.right

theorem certified_all : ∀ i : Fin 8, ∀ r : Fin 6, certified i r = true := by
  decide +kernel

theorem tile_start : ∀ i : Fin 8, (tile i 0).start = phase i := by decide +kernel

theorem tile_end : ∀ i : Fin 8,
    let s := (tile i 6).start
    let e := (phase (turn i)).shift 6
    s.x=e.x ∧ s.y=e.y ∧ s.z=e.z ∧ e.peak ≤ s.peak := by decide +kernel

theorem four_turns : ∀ i : Fin 8, turn (turn (turn (turn i))) = i := by
  decide +kernel

def rowCount (i : Fin 8) (r k : ℕ) : ℕ :=
  let m := 24+r
  let s := tile i r
  counts m 6 0 s.start k + counts m 6 6 s.left k + counts m (m-6) 12 s.left k +
  counts m 6 (m+6) s.right k + counts m (m-11) (m+12) s.right k

def rowGain (i : Fin 8) (r k : ℕ) : ℕ :=
  let m := 24+r
  let s := tile i r
  counts m 6 6 s.left k + counts m 6 (m+6) s.right k

theorem full_row (i : Fin 8) (r : ℕ) (hr : r < 6) (j : ℕ) :
    let m := 24+r+6*j
    Trace (m^2) (2*m+1) ((tile i r).start.shift (6*j))
      ((tile i (r+1)).start.shift (6*j))
      (fun k => rowCount i r k + j * rowGain i r k) := by
  let m := 24+r
  let d := 6*j
  have hd : 6 ∣ d := ⟨j,rfl⟩
  have h2 : 2 ≤ m := by unfold m; omega
  have hm : 24 ≤ m := by unfold m; omega
  have hc : certified i r = true := certified_all i ⟨r,hr⟩
  simp only [certified, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,he⟩,hf⟩ := hc
  have r1 := lift_trace (d:=d) (h:=0) h2 (Or.inl (by decide)) (by omega) (by omega) ha (by omega)
  have r2 := repeat_trace h2 (by decide) hd hb (by omega)
  have r3 := lift_trace (d:=d) (h:=d) h2 (Or.inl (by decide)) (by omega) (by omega) hc (by omega)
  have r4 := repeat_trace h2 (by decide) hd he (by omega)
  have r5 := lift_trace (d:=d) (h:=2*d) h2 (Or.inl (by decide)) (by omega) (by omega) hf (by omega)
  let z := (m+d)^2
  rw [show (m+d)^2+(0+0)=z by rfl] at r1
  rw [show (m+d)^2+(6+0*d) = z+6 by unfold z; omega] at r2
  rw [show (m+d)^2+(12+d) = z+6+(6+d) by unfold z; omega] at r3
  rw [show (m+d)^2+(24+r+6+1*d) = z+6+(6+d)+(m-6) by unfold z m; omega] at r4
  rw [show (m+d)^2+(24+r+12+2*d) = z+6+(6+d)+(m-6)+(6+d) by unfold z m; omega] at r5
  have all := r1.join (r2.join (r3.join (r4.join r5)))
  rw [show 6+((6+d)+((24+r-6)+((6+d)+(24+r-11)))) = 2*(m+d)+1 by unfold m; omega] at all
  refine all.relabel ⟨rfl,rfl,rfl,le_rfl⟩ (fun k => ?_)
  rw [show d/6=j by unfold d; omega]
  simp only [rowCount, rowGain, m]
  ring



end A372983.Family
