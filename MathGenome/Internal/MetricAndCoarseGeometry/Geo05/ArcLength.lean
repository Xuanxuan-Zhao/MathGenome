import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.LengthLaws
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-! Arclength parametrization of a rectifiable curve on a compact interval. -/

open Set

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

private theorem curveLength_ne_top_of_subinterval {γ : ℝ → X} {a b x y : ℝ}
    (hfin : Rectifiable γ a b) (hax : a ≤ x) (hyb : y ≤ b) :
    curveLength γ x y ≠ ⊤ :=
  ((eVariationOn.mono γ (Icc_subset_Icc hax hyb)).trans_lt hfin).ne

private theorem arcLengthParam_sub_eq {γ : ℝ → X} {a b x y : ℝ}
    (hfin : Rectifiable γ a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    arcLengthParam γ a y - arcLengthParam γ a x = (curveLength γ x y).toReal := by
  unfold arcLengthParam
  rw [curveLength_add γ hx.1 hxy,
    ENNReal.toReal_add (curveLength_ne_top_of_subinterval hfin le_rfl hx.2)
      (curveLength_ne_top_of_subinterval hfin hx.1 hy.2),
    add_sub_cancel_left]

/-- Accumulated length is continuous and nondecreasing, and its range on the
curve's domain is the interval from zero to the total length. -/
theorem arcLengthParam_spec {γ : ℝ → X} {a b : ℝ}
    (hγ : IsCurve γ a b) (hfin : Rectifiable γ a b) :
    let s := arcLengthParam γ a
    ContinuousOn s (Icc a b) ∧ MonotoneOn s (Icc a b) ∧
      s '' Icc a b = Icc 0 (s b) := by
  dsimp only
  have hbounded : BoundedVariationOn γ (Icc a b) := hfin.ne
  have hcontinuous : ContinuousOn (arcLengthParam γ a) (Icc a b) := by
    apply ContinuousOn.congr
      (f := variationOnFromTo γ (Icc a b) a)
    · intro x hx
      exact (hbounded.continuousWithinAt_variationOnFromTo_iff
        (left_mem_Icc.mpr hγ.1) hx).2 (hγ.2 x hx)
    · intro x hx
      rw [variationOnFromTo.eq_of_le γ _ hx.1,
        inter_eq_right.mpr (Icc_subset_Icc le_rfl hx.2)]
      rfl
  have hmonotone : MonotoneOn (arcLengthParam γ a) (Icc a b) := by
    intro x hx y hy hxy
    apply sub_nonneg.mp
    rw [arcLengthParam_sub_eq hfin hx hy hxy]
    exact ENNReal.toReal_nonneg
  have hzero : arcLengthParam γ a a = 0 := by simp [arcLengthParam]
  refine ⟨hcontinuous, hmonotone, ?_⟩
  rw [hcontinuous.image_Icc_of_monotoneOn hγ.1 hmonotone, hzero]

/-- A rectifiable curve factors through a 1-Lipschitz curve whose length on
each subinterval equals the width of that interval. -/
theorem exists_arclength_reparametrization {γ : ℝ → X} {a b : ℝ}
    (hγ : IsCurve γ a b) (hfin : Rectifiable γ a b) :
    let s := arcLengthParam γ a
    ∃ η : ℝ → X,
      EqOn γ (η ∘ s) (Icc a b) ∧
      LipschitzOnWith 1 η (Icc 0 (s b)) ∧
      ∀ {r t : ℝ}, 0 ≤ r → r ≤ t → t ≤ s b →
        curveLength η r t = ENNReal.ofReal (t - r) := by
  classical
  let s := arcLengthParam γ a
  obtain ⟨hc, hm, hi⟩ := arcLengthParam_spec hγ hfin
  change ContinuousOn s (Icc a b) at hc
  change MonotoneOn s (Icc a b) at hm
  change s '' Icc a b = Icc 0 (s b) at hi
  have hordered {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      dist (γ x) (γ y) ≤ dist (s x) (s y) := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hm hx hy hxy)), neg_sub]
    change dist (γ x) (γ y) ≤ arcLengthParam γ a y - arcLengthParam γ a x
    rw [arcLengthParam_sub_eq hfin hx hy hxy, dist_edist]
    exact ENNReal.toReal_mono (curveLength_ne_top_of_subinterval hfin hx.1 hy.2)
      (edist_le_curveLength γ hxy)
  have hdist {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      dist (γ x) (γ y) ≤ dist (s x) (s y) := by
    rcases le_total x y with hxy | hyx
    · exact hordered hx hy hxy
    · simpa only [dist_comm (γ y) (γ x), dist_comm (s y) (s x)] using hordered hy hx hyx
  have hpre (r : ℝ) (hr : r ∈ Icc 0 (s b)) : ∃ x ∈ Icc a b, s x = r := by
    rw [← hi] at hr
    exact hr
  -- Extend the factor arbitrarily outside the interval where it is required.
  let η (r : ℝ) : X := if hr : r ∈ Icc 0 (s b) then γ (hpre r hr).choose else γ a
  have hη {r x : ℝ} (hx : x ∈ Icc a b) (hsx : s x = r) : η r = γ x := by
    have hr : r ∈ Icc 0 (s b) := by
      rw [← hi]
      exact ⟨x, hx, hsx⟩
    dsimp only [η]
    rw [dite_eq_left hr]
    obtain ⟨hmem, hvalue⟩ := (hpre r hr).choose_spec
    have hle := hdist hmem hx
    rw [hvalue, hsx, dist_self] at hle
    exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)
  have hfactor : EqOn γ (η ∘ s) (Icc a b) := fun _ hx => (hη hx rfl).symm
  have hlip : LipschitzOnWith 1 η (Icc 0 (s b)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr t ht
    obtain ⟨x, hx, hsx⟩ := hpre r hr
    obtain ⟨y, hy, hsy⟩ := hpre t ht
    rw [hη hx hsx, hη hy hsy, NNReal.coe_one, one_mul, ← hsx, ← hsy]
    exact hdist hx hy
  refine ⟨η, hfactor, hlip, ?_⟩
  intro r t hr hrt ht
  obtain rfl | hlt := hrt.eq_or_lt
  · simp
  obtain ⟨x, hx, hsx⟩ := hpre r ⟨hr, hrt.trans ht⟩
  obtain ⟨y, hy, hsy⟩ := hpre t ⟨hr.trans hrt, ht⟩
  have hxy : x ≤ y := by
    by_contra! hyx
    exact hlt.not_ge (hsx ▸ hsy ▸ hm hy hx hyx.le)
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hmono := hm.mono hsub
  have himage : s '' Icc x y = Icc r t := by
    rw [(hc.mono hsub).image_Icc_of_monotoneOn hxy hmono, hsx, hsy]
  calc
    curveLength η r t = curveLength (η ∘ s) x y :=
      (curveLength_comp_of_monotoneOn η s hmono himage).symm
    _ = curveLength γ x y := (curveLength_congr (hfactor.mono hsub)).symm
    _ = ENNReal.ofReal ((curveLength γ x y).toReal) :=
      (ENNReal.ofReal_toReal (curveLength_ne_top_of_subinterval hfin hx.1 hy.2)).symm
    _ = ENNReal.ofReal (t - r) := by
      rw [← arcLengthParam_sub_eq hfin hx hy hxy]
      change ENNReal.ofReal (s y - s x) = ENNReal.ofReal (t - r)
      rw [hsx, hsy]

end Geo05
