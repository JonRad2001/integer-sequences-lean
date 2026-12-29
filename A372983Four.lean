import A372983CDF
import A372983Table

/-!
Zwei Aussagen des Textes, die bisher nur aus den Tafeln abgelesen waren:
die Dichte ist um 1/4 symmetrisch, und es gibt genau vier Grenzverteilungen.
-/

namespace A372983.Distribution
open A372983 A372983.Family MeasureTheory Set Filter Topology

theorem klemm_spiegel (x : ℝ) : klemm (1-x) = 1 - klemm x := by
  rcases le_total x 0 with h | h
  · rw [klemm_null h, klemm_eins (by linarith)]; ring
  · rcases le_total 1 x with h1 | h1
    · rw [klemm_eins h1, klemm_null (by linarith)]; ring
    · rw [klemm_mitte h h1, klemm_mitte (by linarith) (by linarith)]

/-- Ein gespiegeltes Halbintervall. -/
theorem ioo_spiegel {a b a' b' : ℝ} (h : a+b' = 1/2) (h' : b+a' = 1/2) (c s : ℝ) :
    (Ioo a b).indicator (fun _ => c) (1/2-s) = (Ioo a' b').indicator (fun _ => c) s := by
  by_cases hs : s ∈ Ioo a' b'
  · rw [indicator_of_mem hs, indicator_of_mem]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [indicator_of_notMem hs, indicator_of_notMem]
    intro hc
    exact hs ⟨by linarith [hc.2], by linarith [hc.1]⟩

/-- Die Spiegelung t ↦ 1/2 - t erhaelt die Dichte, an jeder Stelle. -/
theorem dichte_spiegel (i : Fin 8) (s : ℝ) : dichte i (1/2-s) = dichte i s := by
  obtain ⟨ha,h6,hb,_⟩ := tafel_spiegel i
  have a0 : gA i 0 = gA i 5 := ha 0
  have a1 : gA i 1 = gA i 4 := ha 1
  have a2 : gA i 2 = gA i 3 := ha 2
  have b0 : gB i 0 = gB i 6 := hb 0
  have b1 : gB i 1 = gB i 5 := hb 1
  have b2 : gB i 2 = gB i 4 := hb 2
  have pa (k l : ℕ) (h : (k:ℝ)+l = 5) (c : ℝ) :
      (Ioo ((k:ℝ)-2-1/2) ((k:ℝ)-2)).indicator (fun _ => c) (1/2-s) =
      (Ioo ((l:ℝ)-2-1/2) ((l:ℝ)-2)).indicator (fun _ => c) s :=
    ioo_spiegel (by linarith) (by linarith) c s
  have pb (k l : ℕ) (h : (k:ℝ)+l = 6) (c : ℝ) :
      (Ioo ((k:ℝ)-2-1) ((k:ℝ)-2-1/2)).indicator (fun _ => c) (1/2-s) =
      (Ioo ((l:ℝ)-2-1) ((l:ℝ)-2-1/2)).indicator (fun _ => c) s :=
    ioo_spiegel (by linarith) (by linarith) c s
  have null (x : ℝ) (S : Set ℝ) : S.indicator (fun _ => ((gA i 6:ℕ):ℝ)/144) x = 0 := by
    rw [h6]; simp
  unfold dichte
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    null, null,
    pa 0 5 (by norm_num), pa 1 4 (by norm_num), pa 2 3 (by norm_num), pa 3 2 (by norm_num),
    pa 4 1 (by norm_num), pa 5 0 (by norm_num),
    pb 0 6 (by norm_num), pb 1 5 (by norm_num), pb 2 4 (by norm_num), pb 3 3 (by norm_num),
    pb 4 2 (by norm_num), pb 5 1 (by norm_num), pb 6 0 (by norm_num),
    a0, a1, a2, b0, b1, b2]
  ring

/-- Verteilungsfunktion zur Dichte des Typs i. -/
noncomputable def F (i : Fin 8) (t : ℝ) : ℝ := ∫ s in Iic t, dichte i s

/-- Symmetrie um 1/4 fuer die Verteilungsfunktion. -/
theorem F_spiegel (i : Fin 8) (t : ℝ) : F i (1/2-t) = 1 - F i t := by
  obtain ⟨ha,h6,hb,_,hs⟩ := tafel_spiegel i
  have a0 : gA i 0 = gA i 5 := ha 0
  have a1 : gA i 1 = gA i 4 := ha 1
  have a2 : gA i 2 = gA i 3 := ha 2
  have b0 : gB i 0 = gB i 6 := hb 0
  have b1 : gB i 1 = gB i 5 := hb 1
  have b2 : gB i 2 = gB i 4 := hb 2
  have pa (k l : ℕ) (h : (k:ℝ)+l = 5) : c1 k (1/2-t) = 1 - c1 l t := by
    unfold c1
    rw [← klemm_spiegel]
    congr 1
    linarith
  have pb (k l : ℕ) (h : (k:ℝ)+l = 6) : c2 k (1/2-t) = 1 - c2 l t := by
    unfold c2
    rw [← klemm_spiegel]
    congr 1
    linarith
  have hs' : ((gA i 0+gB i 0+(gA i 1+gB i 1)+(gA i 2+gB i 2)+(gA i 3+gB i 3)+(gA i 4+gB i 4)+
      (gA i 5+gB i 5)+(gA i 6+gB i 6) : ℕ):ℝ) = 288 := by
    have : gA i 0+gB i 0+(gA i 1+gB i 1)+(gA i 2+gB i 2)+(gA i 3+gB i 3)+(gA i 4+gB i 4)+
      (gA i 5+gB i 5)+(gA i 6+gB i 6) = 288 := by
      simpa only [partSum, Nat.zero_add] using hs
    exact_mod_cast this
  unfold F
  rw [dichte_integral, dichte_integral]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gew]
  rw [pa 0 5 (by norm_num), pa 1 4 (by norm_num), pa 2 3 (by norm_num), pa 3 2 (by norm_num),
    pa 4 1 (by norm_num), pa 5 0 (by norm_num),
    pb 0 6 (by norm_num), pb 1 5 (by norm_num), pb 2 4 (by norm_num), pb 3 3 (by norm_num),
    pb 4 2 (by norm_num), pb 5 1 (by norm_num), pb 6 0 (by norm_num),
    a0, a1, a2, b0, b1, b2, h6]
  rw [a0, a1, a2, b0, b1, b2, h6] at hs'
  push_cast at hs' ⊢
  linarith

/-- Die vier Zeilen der Tafel. -/
def art (i : Fin 8) : Fin 4 :=
  match i.val with
  | 0 | 1 | 2 | 3 => 0
  | 4 | 5 => 1
  | 6 => 2
  | _ => 3

/-- Zwei Typen haben genau dann dieselbe Grenzverteilung, wenn sie in derselben Zeile stehen. -/
theorem F_gleich {i j : Fin 8} : F i = F j ↔ art i = art j := by
  constructor
  · intro h
    have w (l : Fin 8) : F l (-2) = ((gA l 0 + gB l 0 : ℕ):ℝ)/288 ∧
        F l (-1) = ((gA l 0 + gB l 0 + (gA l 1 + gB l 1) : ℕ):ℝ)/288 := by
      unfold F
      rw [dichte_integral, dichte_integral]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, gew, c1, c2]
      constructor
      · rw [klemm_eins (x := 1-2*(((0:ℕ):ℝ)-2- -2)) (by norm_num),
          klemm_eins (x := 2-2*(((0:ℕ):ℝ)-2- -2)) (by norm_num)]
        repeat rw [klemm_null (by norm_num)]
        push_cast
        ring
      · rw [klemm_eins (x := 1-2*(((0:ℕ):ℝ)-2- -1)) (by norm_num),
          klemm_eins (x := 2-2*(((0:ℕ):ℝ)-2- -1)) (by norm_num),
          klemm_eins (x := 1-2*(((1:ℕ):ℝ)-2- -1)) (by norm_num),
          klemm_eins (x := 2-2*(((1:ℕ):ℝ)-2- -1)) (by norm_num)]
        repeat rw [klemm_null (by norm_num)]
        push_cast
        ring
    have h2 : gA i 0 + gB i 0 = gA j 0 + gB j 0 := by
      have := congrFun h (-2)
      rw [(w i).1, (w j).1, div_left_inj' (by norm_num)] at this
      exact_mod_cast this
    have h1 : gA i 0 + gB i 0 + (gA i 1 + gB i 1) = gA j 0 + gB j 0 + (gA j 1 + gB j 1) := by
      have := congrFun h (-1)
      rw [(w i).2, (w j).2, div_left_inj' (by norm_num)] at this
      exact_mod_cast this
    have klar : ∀ i j : Fin 8, gA i 0 + gB i 0 = gA j 0 + gB j 0 →
        gA i 0 + gB i 0 + (gA i 1 + gB i 1) = gA j 0 + gB j 0 + (gA j 1 + gB j 1) →
        art i = art j := by decide +kernel
    exact klar i j h2 h1
  · intro h
    have klar : ∀ i j : Fin 8, art i = art j → ∀ k : Fin 7, gA i k = gA j k ∧ gB i k = gB j k := by
      decide +kernel
    funext t
    unfold F
    rw [dichte_integral, dichte_integral]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨ha,hb⟩ := klar i j h ⟨k, Finset.mem_range.mp hk⟩
    simp only at ha hb
    rw [gew, gew, ha, hb]

open Classical in
/-- G ist die Grenzverteilungsfunktion von a_n - sqrt n fuer den Start (x,y,z). -/
def Grenz (x y z : ℕ) (G : ℝ → ℝ) : Prop := ∀ t : ℝ, Tendsto (fun N : ℕ =>
  (((Finset.Icc 1 N).filter fun a => (seq x y z a : ℝ) - √(a:ℝ) ≤ t).card : ℝ)/N) atTop (𝓝 (G t))

theorem grenz_F {x y z : ℕ} (h : Weit x y z) : ∃ i : Fin 8,
    (∀ n, 551 ≤ n → seq x y z n = typ i n) ∧ Grenz x y z (F i) := by
  obtain ⟨i,⟨hi,_,hd⟩,_⟩ := familie_voll h
  refine ⟨i, hi, fun t => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun N : ℕ => (2300:ℝ)/√(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hs
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hd t N hN

/-- Genau vier Grenzverteilungen, schon in der Klasse (1) und ebenso in der groesseren. -/
theorem genau_vier :
    {G : ℝ → ℝ | ∃ x y z, Zul x y z ∧ Grenz x y z G}.encard = 4 ∧
    {G : ℝ → ℝ | ∃ x y z, Weit x y z ∧ Grenz x y z G}.encard = 4 := by
  let r : Fin 4 → Fin 8 := ![0,4,6,7]
  have hr : ∀ a, art (r a) = a := by decide +kernel
  have hinj : Function.Injective fun a => F (r a) := by
    intro a b h
    have := F_gleich.mp h
    rwa [hr, hr] at this
  have hcard : (range fun a => F (r a)).encard = 4 := by
    rw [← image_univ, hinj.encard_image, encard_univ]
    simp
  have auf {x y z : ℕ} (h : Weit x y z) {G : ℝ → ℝ} (hG : Grenz x y z G) :
      G ∈ range fun a => F (r a) := by
    obtain ⟨i,_,hi⟩ := grenz_F h
    refine ⟨art i, ?_⟩
    have e : F (r (art i)) = F i := F_gleich.mpr (hr _)
    change F (r (art i)) = G
    rw [e]
    funext t
    exact tendsto_nhds_unique (hi t) (hG t)
  have da (a : Fin 4) : ∃ x y z, Zul x y z ∧ Grenz x y z (F (r a)) := by
    have hz := (zeuge_zul (r a)).1
    obtain ⟨i,hi,hg⟩ := grenz_F (zul_weit hz)
    have : r a = i := typ_verschieden (N:=551) fun k => hi _ (by omega)
    exact ⟨_,_,_,hz,this ▸ hg⟩
  constructor
  · rw [← hcard]
    congr 1
    ext G
    constructor
    · rintro ⟨x,y,z,h,hG⟩
      exact auf (zul_weit h) hG
    · rintro ⟨a,rfl⟩
      exact da a
  · rw [← hcard]
    congr 1
    ext G
    constructor
    · rintro ⟨x,y,z,h,hG⟩
      exact auf h hG
    · rintro ⟨a,rfl⟩
      obtain ⟨x,y,z,h,hg⟩ := da a
      exact ⟨x,y,z,zul_weit h,hg⟩






end A372983.Distribution
