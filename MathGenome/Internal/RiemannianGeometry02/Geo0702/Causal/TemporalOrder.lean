import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LipschitzCalculus
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TemporalOrder
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoMetricData
import Mathlib.Topology.LocallyConstant.Basic
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.PartitionData SmoothManifolds.TangentData
open P202.CurveData
open Geo0701.PseudoMetricData.Specs (gradient differential)
open Specs.Geo0702.Causal.LipschitzCalculus Specs.Geo0702.Causal.TemporalOrder
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

open private time_pos from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {c : ℝ → M} {a b : ℝ}

private theorem pastTimelike_pairing_pos {g : LorentzMetric S} (o : TimeOrientation g)
    {p : M} {w v : TangentSpace S p} (hw : w ∈ o.past p)
    (hv : v ∈ o.closedFuture p) (hne : v ≠ 0) :
    0 < g.toPseudoMetric.form p w v := by
  obtain ⟨e, he, _, hp, hc, _⟩ := ConeAlgebra.adaptedCoordinates o p
  have hv' := (hc v).mp hv
  have hw' := (hp w).mp hw
  have hvpos := time_pos hv' (fun h => hne (e.injective (h.trans e.map_zero.symm)))
  have hlt := mul_lt_mul_of_pos_right (neg_lt_neg hw') hvpos
  have hle := mul_le_mul_of_nonneg_left hv' (norm_nonneg (e w).2)
  have hinner := real_inner_le_norm (-(e w).2) (e v).2
  rw [inner_neg_left, norm_neg] at hinner
  rw [he]
  linarith

private theorem smoothAt (f : GlobalSmooth S) (p : M) :
    ScalarContDiffAt ⊤ S.smoothStructure.val f.val p :=
  (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property p

private theorem scalarVelocity_eq_pairing (X : Spacetime S) (f : GlobalSmooth S)
    (hf : ∀ t ∈ Icc a b, ScalarContDiffAt ⊤ S.smoothStructure.val f.val (c t))
    {t : ℝ} (ht : t ∈ Icc a b) :
    scalarVelocity c a b f.val hf t =
      X.metric.toPseudoMetric.form (c t) (gradient X.metric.toPseudoMetric f (c t))
        (velocity S c t) := by
  rw [Geo0701.PseudoMetricData.gradient_pairing]
  change _ = P202.ConnectionData.scalarDerivative S f.val (c t) (velocity S c t)
  rw [P202.Geometry.ConnectionForms.scalarDerivative_representative f.val f (c t)
    Filter.EventuallyEq.rfl, scalarVelocity, dite_eq_left ht]
  rfl

private theorem scalarVelocity_nonneg_ae (X : Spacetime S) (f : GlobalSmooth S)
    (hf : ∀ t ∈ Icc a b, ScalarContDiffAt ⊤ S.smoothStructure.val f.val (c t))
    (hfgrad : HasPastTimelikeOrZeroGradient X f)
    (hc : IsFutureCausalOn X.timeOrientation c a b) :
    0 ≤ᵐ[volume.restrict (Ioo a b)] scalarVelocity c a b f.val hf := by
  filter_upwards [hc.2.2, ae_restrict_mem measurableSet_Ioo] with t hv ht
  change 0 ≤ scalarVelocity c a b f.val hf t
  rw [scalarVelocity_eq_pairing X f hf (Ioo_subset_Icc_self ht)]
  rcases hfgrad (c t) with hzero | hpast
  · simp [hzero]
  by_cases h : velocity S c t = 0
  · simp [h]
  exact (pastTimelike_pairing_pos X.timeOrientation hpast hv.2 h).le

private theorem locallyLipschitz_mono {I J : Set ℝ} (hIJ : I ⊆ J)
    (hc : LocallyLipschitzInChartsOn S c J) :
    LocallyLipschitzInChartsOn S c I := by
  refine ⟨hc.1.mono hIJ, ?_⟩
  intro t ht
  obtain ⟨e, he, hct, U, hU, hm, K, hK⟩ := hc.2 t (hIJ ht)
  exact ⟨e, he, hct, U, nhdsWithin_mono t hIJ hU, hm, K, hK⟩

/-- Integrating the coordinate velocity on small intervals makes the
restriction locally constant. Connectedness joins those local results. -/
private theorem eq_on_of_velocity_ae_zero
    (hc : LocallyLipschitzInChartsOn S c (Icc a b))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b), velocity S c t = 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : c s = c t := by
  let d : Icc a b → M := fun x => c x
  have hlocal : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨e, he, hx, U, hU, hm, _, _⟩ := hc.2 x x.property
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    have hclosed : Metric.closedBall x.val (δ / 2) ∩ Icc a b ⊆ U :=
      (inter_subset_inter_left _ (Metric.closedBall_subset_ball (by linarith))).trans hsub
    have hnear : ∀ᶠ y : Icc a b in 𝓝 x, y.val ∈ Metric.closedBall x.val (δ / 2) :=
      (continuous_subtype_val.continuousAt :
        ContinuousAt (Subtype.val : Icc a b → ℝ) x).eventually
        (Metric.closedBall_mem_nhds _ (by positivity))
    filter_upwards [hnear] with y hy
    have hsub' : uIcc y.val x.val ⊆ Icc a b := uIcc_subset_Icc y.property x.property
    have hball : uIcc y.val x.val ⊆ Metric.closedBall x.val (δ / 2) := by
      rw [Real.closedBall_eq_Icc] at hy ⊢
      apply uIcc_subset_Icc hy
      exact ⟨by linarith, by linarith⟩
    have hmap : MapsTo c (uIcc y.val x.val) e.source :=
      hm.mono_left ((subset_inter hball hsub').trans hclosed)
    have hpair {l r : ℝ} (hlr : l ≤ r) (hset : Icc l r = uIcc y.val x.val) : c l = c r := by
      have hJ : Icc l r ⊆ Icc a b := hset ▸ hsub'
      have hmap' : MapsTo c (Icc l r) e.source := hset ▸ hmap
      obtain ⟨_, _, hftc⟩ :=
        chart_calculus hlr (locallyLipschitz_mono hJ hc) e he hmap'
      have hz : chartVelocity e he c =ᵐ[volume.restrict (uIoc l r)] 0 := by
        rw [uIoc_of_le hlr, ← restrict_Ioo_eq_restrict_Ioc]
        have hJ' : Ioo l r ⊆ Ioo a b := by
          simpa only [uIoo_of_le hlr] using
            (uIoo_subset_Ioo (hJ (left_mem_Icc.mpr hlr)) (hJ (right_mem_Icc.mpr hlr)))
        filter_upwards [ae_mono (Measure.restrict_mono hJ' le_rfl) hv,
          ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz hzmem
        simp [chartVelocity, hmap' (Ioo_subset_Icc_self hzmem), hz]
      rw [intervalIntegral.integral_congr_ae_restrict hz] at hftc
      simp only [Pi.zero_apply, intervalIntegral.integral_zero] at hftc
      exact e.injOn (hmap' (left_mem_Icc.mpr hlr)) (hmap' (right_mem_Icc.mpr hlr))
        (Subtype.ext ((sub_eq_zero.mp hftc.symm).symm))
    rcases le_total y.val x.val with h | h
    · exact hpair h (uIcc_of_le h).symm
    · exact (hpair h (uIcc_of_ge h).symm).symm
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hlocal.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩

theorem nondecreasing_on_causal_arc : NondecreasingOnCausalArc.{u} := by
  intro n M _ S X f hf c a b hc
  let hsmooth : ∀ t ∈ Icc a b, ScalarContDiffAt ⊤ S.smoothStructure.val f.val (c t) :=
    fun t _ => smoothAt f (c t)
  obtain ⟨_, _, _, hftc⟩ := scalar_calculus hc.1 hc.2.1 f.val hsmooth
  have hnonneg := scalarVelocity_nonneg_ae X f hsmooth hf hc
  rw [restrict_Ioo_eq_restrict_Icc] at hnonneg
  exact sub_nonneg.mp (hftc ▸ intervalIntegral.integral_nonneg_of_ae_restrict hc.1 hnonneg)

/-- The compact-arc order applies to any two parameters of a causal
curve on a real interval, including unbounded intervals. -/
theorem monotoneOn_causal_interval (X : Spacetime S) (f : GlobalSmooth S)
    (hf : HasPastTimelikeOrZeroGradient X f) {J : Set ℝ}
    (hc : IsFutureCausalOnInterval X.timeOrientation c J) :
    MonotoneOn (f.val ∘ c) J := by
  intro s hs t ht hst
  exact nondecreasing_on_causal_arc X f hf c s t
    (hc.2 s t hst (hc.1.out hs ht))

theorem strict_increase_on_causal_arc : StrictIncreaseOnCausalArc.{u} := by
  intro n M _ S X f hf c a b hc hnc
  have hfweak : HasPastTimelikeOrZeroGradient X f := fun p => Or.inr (hf p)
  have hle := nondecreasing_on_causal_arc X f hfweak c a b hc
  by_contra! hge
  let hsmooth : ∀ t ∈ Icc a b, ScalarContDiffAt ⊤ S.smoothStructure.val f.val (c t) :=
    fun t _ => smoothAt f (c t)
  obtain ⟨_, _, hint, hftc⟩ := scalar_calculus hc.1 hc.2.1 f.val hsmooth
  have hnonneg := scalarVelocity_nonneg_ae X f hsmooth hfweak hc
  rw [restrict_Ioo_eq_restrict_Ioc] at hnonneg
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hc.1 hnonneg hint).mp
    (hftc.trans (sub_eq_zero.mpr (le_antisymm hge hle)))
  rw [← restrict_Ioo_eq_restrict_Ioc] at hz
  have hv : ∀ᵐ t ∂volume.restrict (Ioo a b), velocity S c t = 0 := by
    filter_upwards [hz, hc.2.2, ae_restrict_mem measurableSet_Ioo] with t hz hv ht
    change scalarVelocity c a b f.val hsmooth t = 0 at hz
    rw [scalarVelocity_eq_pairing X f hsmooth (Ioo_subset_Icc_self ht)] at hz
    exact not_not.mp (fun hn =>
      (ne_of_gt (pastTimelike_pairing_pos X.timeOrientation (hf (c t)) hv.2 hn)) hz)
  obtain ⟨s, hs, t, ht, hst⟩ := hnc
  exact hst (eq_on_of_velocity_ae_zero hc.2.1 hv hs ht)

theorem isCauchyTimeFunction_of_temporal : TemporalWithCauchyRange.{u} := by
  intro n M _ S X f hf hrange
  refine ⟨⟨continuous_iff_continuousAt.mpr (fun p =>
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (smoothAt f p) |>.1), ?_⟩, hrange⟩
  rintro p q ⟨a, b, c, hc, rfl, rfl⟩ hpq
  exact strict_increase_on_causal_arc X f hf c a b hc
    ⟨a, left_mem_Icc.mpr hc.1, b, right_mem_Icc.mpr hc.1, hpq⟩

end Geo0702.Causal
