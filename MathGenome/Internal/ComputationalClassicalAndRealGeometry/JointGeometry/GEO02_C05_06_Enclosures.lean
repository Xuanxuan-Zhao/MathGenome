import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_RootIsolation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06_Enclosures
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Field

namespace JointGeometry.GEO02_C05_06_Enclosures

open JointGeometry.Specs (IsCompleteIsolation IsolatesRoot)
open Specs.GEO02.EffectiveIndex (CodedPolynomial Valid polynomial realPolynomial)
open Specs.JointGeometry.GEO02_RootIsolation
  (Interval Refines acceptsRefinement candidate firstAccepted)
open Specs.JointGeometry.GEO02_C05_06_Enclosures hiding enclose select acceptAway acceptResult

local notation "rawEnclose" => Specs.JointGeometry.GEO02_C05_06_Enclosures.enclose

def enclose : EncloseType := rationalEnclose
def select : SelectType := Specs.JointGeometry.GEO02_C05_06_Enclosures.select
def acceptAway : AwayTestType := @Specs.JointGeometry.GEO02_C05_06_Enclosures.acceptAway
def acceptResult : ResultTestType := @Specs.JointGeometry.GEO02_C05_06_Enclosures.acceptResult

private def realEnds (I : Interval) : ℝ × ℝ := (I.1, I.2)

private theorem cast_enclose (op : Operation) (I J : Interval) :
    realEnds (rawEnclose op I J) = rawEnclose op (realEnds I) (realEnds J) := by
  cases op <;> simp [Specs.JointGeometry.GEO02_C05_06_Enclosures.enclose, realEnds]

private theorem mul_bounds {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b) (t : ℝ) :
    min (a * t) (b * t) ≤ z * t ∧ z * t ≤ max (a * t) (b * t) := by
  by_cases ht : 0 ≤ t
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha ht),
      (mul_le_mul_of_nonneg_right hb ht).trans (le_max_right _ _)⟩
  · have hn := le_of_not_ge ht
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hn),
      (mul_le_mul_of_nonpos_right ha hn).trans (le_max_left _ _)⟩

theorem containment : Containment := by
  intro op I J x y hx hy hdom
  change (realEnds (rawEnclose op I J)).1 ≤ value op x y ∧
    value op x y ≤ (realEnds (rawEnclose op I J)).2
  rw [cast_enclose]
  obtain ⟨hlx, hxu⟩ := hx
  obtain ⟨hly, hyu⟩ := hy
  cases op
  · exact ⟨add_le_add hlx hly, add_le_add hxu hyu⟩
  · have ha := mul_bounds hly hyu (I.1 : ℝ)
    have hb := mul_bounds hly hyu (I.2 : ℝ)
    simp only [mul_comm _ (I.1 : ℝ)] at ha
    simp only [mul_comm _ (I.2 : ℝ)] at hb
    have hc := mul_bounds hlx hxu y
    exact ⟨(min_le_min ha.1 hb.1).trans hc.1, hc.2.trans (max_le_max ha.2 hb.2)⟩
  · exact ⟨neg_le_neg hxu, neg_le_neg hlx⟩
  · rcases hdom rfl with h | h
    · have hn : (I.2 : ℝ) < 0 := by exact_mod_cast h
      have hxn := hxu.trans_lt hn
      exact ⟨(inv_le_inv_of_neg hn hxn).2 hxu,
        (inv_le_inv_of_neg hxn (hlx.trans_lt hxn)).2 hlx⟩
    · have hp : 0 < (I.1 : ℝ) := by exact_mod_cast h
      have hxp := hp.trans_le hlx
      exact ⟨inv_anti₀ hxp hxu, inv_anti₀ hp hlx⟩

private theorem continuous_enclose (op : Operation) (x y : ℝ) (hx : op = .inv → x ≠ 0) :
    ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => rawEnclose op z.1 z.2)
      ((x, x), (y, y)) := by
  let z₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((x, x), (y, y))
  have a : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1) z₀ :=
    (continuous_fst.comp continuous_fst).continuousAt
  have b : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2) z₀ :=
    (continuous_snd.comp continuous_fst).continuousAt
  have c : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1) z₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have d : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2) z₀ :=
    (continuous_snd.comp continuous_snd).continuousAt
  cases op
  · exact (a.add c).prodMk (b.add d)
  · exact ContinuousAt.prodMk (((a.mul c).min (a.mul d)).min ((b.mul c).min (b.mul d)))
      (((a.mul c).max (a.mul d)).max ((b.mul c).max (b.mul d)))
  · exact b.neg.prodMk a.neg
  · exact (b.inv₀ (hx rfl)).prodMk (a.inv₀ (hx rfl))

private theorem endpoints_close {I : Interval} {x δ : ℝ} (hx : Contains I x)
    (hw : (I.2 : ℝ) - I.1 < δ) : dist (realEnds I) (x, x) < δ := by
  obtain ⟨hl, hu⟩ := hx
  rw [Prod.dist_eq, max_lt_iff]
  change dist (I.1 : ℝ) x < δ ∧ dist (I.2 : ℝ) x < δ
  simp only [Real.dist_eq, abs_lt]
  constructor <;> constructor <;> linarith

theorem convergence : Convergence := by
  intro op x y hx l u hl hu
  have hε : 0 < min (value op x y - l) (u - value op x y) :=
    lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (continuous_enclose op x y hx) _ hε
  refine ⟨δ, hδ, fun I J hI hJ hwi hwj => ?_⟩
  have h := hclose (x := (realEnds I, realEnds J))
    (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨endpoints_close hI hwi, endpoints_close hJ hwj⟩)
  have center : rawEnclose op (x, x) (y, y) = (value op x y, value op x y) := by
    cases op <;> simp [Specs.JointGeometry.GEO02_C05_06_Enclosures.enclose, value]
  change dist (rawEnclose op (realEnds I) (realEnds J)) (rawEnclose op (x, x) (y, y)) < _ at h
  rw [center, ← cast_enclose, Prod.dist_eq, max_lt_iff] at h
  change dist ((rawEnclose op I J).1 : ℝ) (value op x y) < _ ∧
    dist ((rawEnclose op I J).2 : ℝ) (value op x y) < _ at h
  simp only [Real.dist_eq, abs_lt, lt_min_iff] at h
  exact ⟨by linarith [h.1.1, min_le_left (value op x y - l) (u - value op x y)],
    by linarith [h.2.2.2]⟩


open private acceptsInterval_iff firstAccepted_passes acceptedCandidate_exists
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_RootIsolation

private theorem bounded_refinement_iff {K : Subfield ℝ} (E : EffectiveField K)
    (O : EffectiveOrder E.toEffectiveRing) (order : StorageOrder 1) (P : CodedPolynomial E)
    (hP : Valid E order P) (hp : polynomial E P ≠ 0) (I J : Interval) :
    acceptsRefinement E O order P I 1 J = true ↔
      Refines I J 1 ∧ IsolatesRoot (realPolynomial E P) J.1 J.2 := by
  simp only [acceptsRefinement, Bool.and_eq_true, decide_eq_true_eq,
    acceptsInterval_iff E O order P hP hp J]

private theorem retains_root {p : Polynomial ℝ} {I J : Interval} {x : ℝ} {w : ℚ}
    (hI : IsolatesRoot p I.1 I.2) (hx : BracketsRoot p I x)
    (hJ : IsolatesRoot p J.1 J.2) (href : Refines I J w) : BracketsRoot p J x := by
  obtain ⟨y, hy, _⟩ := hJ.2.2.2
  obtain ⟨z, _, huz⟩ := hI.2.2.2
  have hl : (I.1 : ℝ) < J.1 := by exact_mod_cast href.1
  have hu : (J.2 : ℝ) < I.2 := by exact_mod_cast href.2.1
  have hy' : BracketsRoot p I y := ⟨hl.trans hy.1, hy.2.1.trans hu, hy.2.2⟩
  have h := (huz y hy').trans (huz x hx).symm
  exact h ▸ hy

private theorem small_refinement {K : Subfield ℝ} (E : EffectiveField K)
    (O : EffectiveOrder E.toEffectiveRing) (order : StorageOrder 1) (P : CodedPolynomial E)
    (hP : Valid E order P) (hp : polynomial E P ≠ 0) (I : Interval)
    (hI : IsolatesRoot (realPolynomial E P) I.1 I.2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : Interval, Refines I J 1 ∧ IsolatesRoot (realPolynomial E P) J.1 J.2 ∧
      (J.2 : ℝ) - J.1 < δ := by
  obtain ⟨w, hw, hw'⟩ := exists_rat_btwn
    (lt_min hδ (zero_lt_one : (0 : ℝ) < 1))
  have hwpos : 0 < w := by exact_mod_cast hw
  obtain ⟨h, hJ⟩ := GEO02_RootIsolation.refinement K E O order P I w hP hp hI hwpos
  let J := firstAccepted (acceptsRefinement E O order P I w) h
  change Refines I J w ∧ IsolatesRoot (realPolynomial E P) J.1 J.2 at hJ
  have hwle : w ≤ 1 := by exact_mod_cast ((hw'.trans_le (min_le_right δ 1)).le)
  have hjw : (J.2 : ℝ) - J.1 ≤ (w : ℝ) := by exact_mod_cast hJ.1.2.2
  exact ⟨J, ⟨hJ.1.1, hJ.1.2.1, hJ.1.2.2.trans hwle⟩, hJ.2,
    hjw.trans_lt (hw'.trans_le (min_le_left δ 1))⟩

private theorem away_of_small {I : Interval} {x : ℝ} (hx : x ≠ 0) (h : Contains I x)
    (hw : (I.2 : ℝ) - I.1 < |x|) : AwayFromZero I := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [abs_of_neg hneg] at hw
    have ht : (I.2 : ℝ) < 0 := by linarith [h.1]
    exact Or.inl (by exact_mod_cast ht)
  · rw [abs_of_pos hpos] at hw
    have ht : 0 < (I.1 : ℝ) := by linarith [h.2]
    exact Or.inr (by exact_mod_cast ht)

private theorem BracketsRoot.contains {p : Polynomial ℝ} {I : Interval} {x : ℝ}
    (h : BracketsRoot p I x) : Contains I x :=
  ⟨h.1.le, h.2.1.le⟩

theorem awayRefinement : AwayRefinement := by
  intro K E O order P I x hP hp hI hx hx0
  obtain ⟨J, href, hiso, hw⟩ := small_refinement E O order P hP hp I hI (abs_pos.mpr hx0)
  have hAway := away_of_small hx0 (BracketsRoot.contains (retains_root hI hx hiso href)) hw
  have htest (A : Interval) : acceptAway E O order P I A = true ↔
      (Refines I A 1 ∧ IsolatesRoot (realPolynomial E P) A.1 A.2) ∧ AwayFromZero A := by
    simp only [acceptAway, Specs.JointGeometry.GEO02_C05_06_Enclosures.acceptAway,
      Bool.and_eq_true, decide_eq_true_eq, bounded_refinement_iff E O order P hP hp]
  have h := acceptedCandidate_exists ((htest J).mpr ⟨⟨href, hiso⟩, hAway⟩)
  refine ⟨h, ?_⟩
  obtain ⟨⟨hr, hi⟩, ha⟩ := (htest _).mp (firstAccepted_passes _ h)
  exact ⟨hr, hi, retains_root hI hx hi hr, ha⟩

private theorem accepts_domain (op : Operation) (I : Interval) :
    (if op = .inv then decide (AwayFromZero I) else true) = true ↔
      (op = .inv → AwayFromZero I) := by
  by_cases h : op = .inv <;> simp [h]

private theorem inside_point {B I : Interval} {x : ℝ}
    (h : Inside B I) (hx : Contains B x) : (I.1 : ℝ) < x ∧ x < (I.2 : ℝ) := by
  have hl : (I.1 : ℝ) < B.1 := by exact_mod_cast h.1
  have hu : (B.2 : ℝ) < I.2 := by exact_mod_cast h.2
  exact ⟨hl.trans_le hx.1, hx.2.trans_lt hu⟩

private theorem unique_interval {L : List Interval} {I J : Interval} {x : ℝ}
    (h : L.Pairwise (fun A B => A.2 ≤ B.1)) (hi : I ∈ L) (hj : J ∈ L)
    (hix : (I.1 : ℝ) < x ∧ x < (I.2 : ℝ)) (hjx : (J.1 : ℝ) < x ∧ x < (J.2 : ℝ)) :
    I = J := by
  induction L with
  | nil => simp at hi
  | cons A L ih =>
    rcases List.mem_cons.mp hi with rfl | hitail <;> rcases List.mem_cons.mp hj with rfl | hjtail
    · rfl
    · have hab : (I.2 : ℝ) ≤ J.1 := by exact_mod_cast (List.rel_of_pairwise_cons h hjtail)
      exact False.elim ((hjx.1.trans hix.2).not_ge hab)
    · have hab : (J.2 : ℝ) ≤ I.1 := by exact_mod_cast (List.rel_of_pairwise_cons h hitail)
      exact False.elim ((hix.1.trans hjx.2).not_ge hab)
    · exact ih h.of_cons hitail hjtail

theorem resultRefinement : ResultRefinement := by
  intro K E O order op P Q I J x y p L hP hp hQ hq hI hx hJ hy hdom hL hroot
  obtain ⟨U, hU, hUl, hUu⟩ := hL.2.2.2 _ hroot
  obtain ⟨δ, hδ, hclose⟩ := convergence op x y hdom _ _ hUl hUu
  let ρ := if op = .inv then min δ |x| else δ
  have hρ : 0 < ρ := by
    unfold ρ
    split
    · rename_i he
      exact lt_min hδ (abs_pos.mpr (hdom he))
    · exact hδ
  have hρδ : ρ ≤ δ := by unfold ρ; split <;> simp
  obtain ⟨A, hA, hiA, hwA⟩ := small_refinement E O order P hP hp I hI hρ
  obtain ⟨B, hB, hiB, hwB⟩ := small_refinement E O order Q hQ hq J hJ hδ
  have hAx := BracketsRoot.contains (retains_root hI hx hiA hA)
  have hBy := BracketsRoot.contains (retains_root hJ hy hiB hB)
  have hAz (he : op = .inv) : AwayFromZero A :=
    away_of_small (hdom he) hAx (hwA.trans_le (by simpa only [ρ, he, ite_true] using
      (min_le_right δ |x|)))
  obtain ⟨hl, hu⟩ := hclose A B hAx hBy (hwA.trans_le hρδ) hwB
  have hInside : Inside (rawEnclose op A B) U :=
    ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hSelect : (select L (rawEnclose op A B)).isSome := by
    exact List.find?_isSome.mpr ⟨U, hU, decide_eq_true hInside⟩
  have htest (D : Interval × Interval) :
      acceptResult E O order op P Q I J L D = true ↔
      (((Refines I D.1 1 ∧ IsolatesRoot (realPolynomial E P) D.1.1 D.1.2) ∧
        (Refines J D.2 1 ∧ IsolatesRoot (realPolynomial E Q) D.2.1 D.2.2)) ∧
        (op = .inv → AwayFromZero D.1)) ∧
        (select L (rawEnclose op D.1 D.2)).isSome := by
    simp only [acceptResult, Specs.JointGeometry.GEO02_C05_06_Enclosures.acceptResult,
      Bool.and_eq_true, bounded_refinement_iff E O order P hP hp,
      bounded_refinement_iff E O order Q hQ hq, accepts_domain, select]
  have h := acceptedCandidate_exists ((htest (A, B)).mpr ⟨⟨⟨⟨hA, hiA⟩, ⟨hB, hiB⟩⟩, hAz⟩, hSelect⟩)
  refine ⟨h, ?_⟩
  let D := firstAccepted (acceptResult E O order op P Q I J L) h
  obtain ⟨⟨⟨⟨hrA, hiA'⟩, ⟨hrB, hiB'⟩⟩, hz⟩, hs⟩ :=
    (htest D).mp (firstAccepted_passes _ h)
  have hx' := retains_root hI hx hiA' hrA
  have hy' := retains_root hJ hy hiB' hrB
  refine ⟨hrA, hrB, hiA', hiB', hx', hy', hz, ?_⟩
  let C := rawEnclose op D.1 D.2
  let V := (select L C).get hs
  have hv : select L C = some V := (Option.some_get hs).symm
  have hm := List.mem_of_find?_eq_some hv
  have hc : Inside C V := of_decide_eq_true (List.find?_some (p := fun T : Interval => decide (Inside C T)) hv)
  have hzC := containment op D.1 D.2 x y (BracketsRoot.contains hx') (BracketsRoot.contains hy') hz
  have hvz := inside_point hc hzC
  exact ⟨V, hv, hm, hc, hL.2.1 V hm, ⟨hvz.1, hvz.2, hroot⟩,
    fun W hW hWC => unique_interval hL.2.2.1 hW hm (inside_point hWC hzC) hvz⟩

end JointGeometry.GEO02_C05_06_Enclosures
