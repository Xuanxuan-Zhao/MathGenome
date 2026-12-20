import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.C0608
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Variation.MinimalSecondVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Variation.C0608

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ScalarData P202.VolumeVariationData
open MeasureTheory
open scoped CompactlySupported
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
open Specs.Geo0702.Variation.C0608
open Specs.Geo0702.Core.Volume (measureValue)
open P202.Geometry

universe u

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {F : M → N} {i : SmoothImmersion S T F}
  {g : RiemannianMetric S} {h : RiemannianMetric T} {G : Geometry i g h}

private theorem indexForm_eq_volumeIntegral (ν : UnitNormal G) (f : NormalTest S) :
    letI : MeasurableSpace M := borel M
    indexForm ν f = ∫ p, indexIntegrand ν f p ∂measureValue g := by
  letI : MeasurableSpace M := borel M
  obtain ⟨q, hq⟩ := AreaData.indexIntegrand_compact ν f
  have hIndex : indexForm ν f = P202.VolumeData.integral g q :=
    AreaData.indexForm_eq_integral ν f q hq
  rw [hIndex, ← hq]
  exact ((Geo0702.Volume.measure_regular g).2.2 q).symm

theorem secondVariation : SecondVariation.{u} := by
  intro n a b M N _ _ S T F i g h G hmin ν V f hvel
  rw [← indexForm_eq_volumeIntegral ν f]
  exact MinimalSecondVariation.minimalAreaSecondDerivative hmin ν V f hvel

theorem stabilityCriterion : StabilityCriterion.{u} :=
  MinimalSecondVariation.normalStability_iff_secondVariation

private theorem shapeNormSq_nonneg (ν : UnitNormal G) (p : M) :
    0 ≤ shapeNormSq ν p := by
  obtain ⟨e, he⟩ := RicciScalarBianchi.exists_orthonormal_basis g p
  unfold shapeNormSq
  change 0 ≤ P202.RicciData.metricTrace g p _
  rw [RicciScalarBianchi.metricTrace_orthonormal g p e he]
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ pairing g p (shapeOperator ν p (e j)) (shapeOperator ν p (e j))
  exact SmoothMetrics.pairing_self_nonneg g p _

private theorem gradient_constant (c : ℝ) (p : M) :
    (gradient g (algebraMap ℝ (GlobalSmooth S) c)).val p = 0 := by
  apply (musical g p).injective
  apply LinearMap.ext
  intro v
  rw [ScalarCalculus.musical_apply, ScalarCalculus.gradient_pairing, map_zero,
    LinearMap.zero_apply]
  rw [ConnectionForms.scalarDerivative_representative _ _ p Filter.EventuallyEq.rfl]
  change v.val (SmoothManifolds.globalToGerm S p (algebraMap ℝ (GlobalSmooth S) c)) = 0
  rw [(SmoothManifolds.globalToGerm S p).commutes]
  exact SmoothManifolds.derivation_kills_constants _ v c

theorem constantTestNegative : ConstantTestNegative.{u} := by
  intro n a b M N _ _ S T F i g h G ν hclosed hne hRic
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : CompactSpace M := ⟨hclosed.1⟩
  let μ := measureValue g
  letI : IsFiniteMeasureOnCompacts μ :=
    ⟨fun K hK => (Geo0702.Volume.measure_regular g).2.1 K hK⟩
  let f : NormalTest S :=
    ⟨algebraMap ℝ (GlobalSmooth S) 1, HasCompactSupport.of_compactSpace _,
      by rw [hclosed.2, Set.compl_empty]; exact Set.subset_univ _⟩
  have hf (p : M) : f.val.val p = 1 := rfl
  have hIntegrand : indexIntegrand ν f = fun p => -(shapeNormSq ν p + normalRicci ν p) := by
    funext p
    have hgrad : (gradient g f.val).val p = 0 := gradient_constant 1 p
    simp [indexIntegrand, hf p, hgrad]
  have hIndex : indexForm ν f = -(∫ p, (shapeNormSq ν p + normalRicci ν p) ∂μ) := by
    rw [indexForm_eq_volumeIntegral, hIntegrand, integral_neg]
  refine ⟨f, hf, hIndex, ?_⟩
  have hpos (p : M) : 0 < shapeNormSq ν p + normalRicci ν p :=
    add_pos_of_nonneg_of_pos (shapeNormSq_nonneg ν p) (hRic p)
  obtain ⟨q, hq⟩ := AreaData.indexIntegrand_compact ν f
  have hq' : (fun p => -q p) = fun p => shapeNormSq ν p + normalRicci ν p := by
    funext p
    rw [congrFun (hq.trans hIntegrand) p, neg_neg]
  have hInt : Integrable (fun p => shapeNormSq ν p + normalRicci ν p) μ :=
    hq' ▸ (q.integrable (μ := μ)).neg
  have hsupport : Function.support (fun p => shapeNormSq ν p + normalRicci ν p) = Set.univ :=
    Set.eq_univ_of_forall fun p => (hpos p).ne'
  have hvolume : 0 < μ Set.univ :=
    Geo0702.Volume.measure_open_pos g Set.univ isOpen_univ
      (Set.nonempty_iff_univ_nonempty.mp hne)
  rw [hIndex, neg_lt_zero]
  apply (integral_pos_iff_support_of_nonneg (fun p => (hpos p).le) hInt).2
  rwa [hsupport]

theorem strictlyNegativeVariation : StrictlyNegativeVariation.{u} := by
  intro n a M N _ _ S T F i g h G hmin ν hclosed hne hRic
  obtain ⟨f, hf, _, hfneg⟩ := constantTestNegative ν hclosed hne hRic
  obtain ⟨V, _, _, _, hvel, _, _⟩ := NormalTests.realizeNormalTest ν f
  exact ⟨V, f, hf, hvel,
    (MinimalSecondVariation.minimalAreaSecondDerivative hmin ν V f hvel).deriv.symm ▸ hfneg⟩

theorem emptyArea : EmptyArea.{u} := by
  intro n a b M N _ _ _ S T F V h
  funext s
  change localVolumeChange (sliceMetric V h) s = 0
  rw [VolumeFirstVariation.localVolumeChange_eq_localDensityDifference]
  exact SmoothManifolds.DensityIntegralResults.integral_zero
    (P202.Geometry.RiemannianVolume.densityIntegral_properties S).1 _
    (funext isEmptyElim)

theorem emptyStability : EmptyStability.{u} := by
  intro n a b M N _ _ _ S T F i g h G ν
  have hz (f : NormalTest S) : indexForm ν f = 0 :=
    (indexForm_eq_volumeIntegral ν f).trans integral_of_isEmpty
  exact ⟨hz, fun f => (hz f).ge⟩

theorem instability_iff_nonempty : InstabilityIffNonempty.{u} := by
  intro n a b M N _ _ S T F i g h G _ ν hclosed hRic
  constructor
  · rintro ⟨f, hf⟩
    by_contra hn
    letI : IsEmpty M := not_nonempty_iff.mp hn
    exact (not_lt_of_ge ((emptyStability ν).2 f)) hf
  · intro hn
    obtain ⟨f, _, _, hf⟩ := constantTestNegative ν hclosed hn hRic
    exact ⟨f, hf⟩

end Geo0702.Variation.C0608
