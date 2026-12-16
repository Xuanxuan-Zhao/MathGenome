import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Signs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignExamples

open Filter MeasureTheory OrdinaryV89
open scoped Topology BigOperators ENNReal

namespace ShiftLimits.Classical.Signs

open SignsSpec
open SignSymmetrySpec (empiricalLaw SignVector targetPoint magnitude assignSigns)
open SignExamplesSpec (noObservations)

universe u

theorem prefixLawFormula : prefixLawFormulaStatement.{u} := by
  intro Ω _ sample N hN
  change ((N - 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ n ∈ LocalUniformity.initialSegment (N - 1 + 1), Measure.dirac (sample n) = _
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN.ne')]

private theorem tendsto_prefixIndex : Tendsto (fun N : ℕ => N - 1) atTop atTop :=
  tendsto_atTop_atTop.mpr (fun N => ⟨N + 1, fun n hn => by omega⟩)

private theorem tendsto_prefixLaw {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω]
    {sample : ℕ → Ω} {μ : ProbabilityMeasure Ω}
    (h : Tendsto (empiricalLaw sample) atTop (𝓝 μ)) :
    Tendsto (prefixLaw sample) atTop (𝓝 μ) :=
  h.comp tendsto_prefixIndex

private theorem tendsto_empiricalLaw_on_prefixIndex {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω]
    {sample : ℕ → Ω} {μ : ProbabilityMeasure Ω} {l : Filter ℕ}
    (h : Tendsto (prefixLaw sample) l (𝓝 μ)) :
    Tendsto (empiricalLaw sample) (map (fun N : ℕ => N - 1) l) (𝓝 μ) :=
  tendsto_map' h

private theorem pred_map_le_atTop {l : Filter ℕ} (hl : l ≤ atTop) :
    map (fun N : ℕ => N - 1) l ≤ atTop :=
  (map_mono hl).trans tendsto_prefixIndex

theorem independentSigns : independentSignsStatement.{u} :=
  SignSymmetry.independentSigns

theorem singleTargetConverse : singleTargetConverseStatement.{u} :=
  SignSymmetry.singleTargetConverse

theorem empiricalSignLaw : empiricalSignLawStatement.{u} := by
  intro r B hReal hDistinct hE k Z hZ Y _ _ _ _ _ T hT hEntropy y μ l _ hl hμ
  exact SignSymmetry.empiricalSignLaw r B hReal hDistinct hE k Z hZ Y T hT hEntropy y μ
    (map (fun N : ℕ => N - 1) l) (pred_map_le_atTop hl) (tendsto_empiricalLaw_on_prefixIndex hμ)

private theorem conditionalSigns_of_empiricalLaw {r : ℕ} {B : SignSymmetrySpec.AffineObservations r}
    (h : SignExamplesSpec.ConditionalSigns.{u} B) : ConditionalSigns.{u} B := by
  intro k Z hZ Y _ _ _ _ _ T hT hEntropy y μ l _ hl hμ
  exact h k Z hZ Y T hT hEntropy y μ (map (fun N : ℕ => N - 1) l)
    (pred_map_le_atTop hl) (tendsto_empiricalLaw_on_prefixIndex hμ)

theorem conditionalSignLaw : conditionalSignLawStatement.{u} := by
  intro r B hReal hDistinct hE
  exact conditionalSigns_of_empiricalLaw (SignLaw.conditionalSignLaw r B hReal hDistinct hE)

theorem unobservedLaws : unobservedLawsStatement := by
  obtain ⟨magnitudes, targets⟩ := SignLaw.unobservedLaws
  constructor
  · intro r B hReal
    obtain ⟨μ, hμ⟩ := magnitudes r B hReal
    exact ⟨μ, tendsto_prefixLaw hμ⟩
  · intro r B hReal hDistinct hE
    obtain ⟨μ, hμ⟩ := targets r B hReal hDistinct hE
    exact ⟨μ, tendsto_prefixLaw hμ⟩

open private punit_zeroEntropy from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle
open private continuous_magnitude continuous_assignSigns from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignSymmetry
open private map_empiricalLaw from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignExamples

theorem unobservedSignMixture : unobservedSignMixtureStatement := by
  intro r B hReal hDistinct hE
  obtain ⟨ν, hν⟩ := unobservedLaws.2 r B hReal hDistinct hE
  have hMag : Continuous (magnitude (r := r)) := continuous_magnitude
  have hμ : Tendsto (prefixLaw (fun n => magnitude (targetPoint B n))) atTop
      (𝓝 (ν.map magnitude)) :=
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hMag).congr
      (fun N => map_empiricalLaw hMag.measurable _ (N - 1))
  refine ⟨ν.map magnitude, ν, hμ, hν, ?_⟩
  let W := (Fin 0 → ↥K) × PUnit.{1}
  let ι (x : SignVector r) : SignVector r × W := (x, noObservations.point 0, PUnit.unit)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  have hJoint : Tendsto
      (prefixLaw (fun n => (targetPoint B n, noObservations.point n, (id^[n]) PUnit.unit)))
      atTop (𝓝 (ν.map ι)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hι).congr
      (fun N => (map_empiricalLaw hι.measurable _ (N - 1)).trans ?_)
    congr 1
    funext n
    exact Prod.ext rfl (Subsingleton.elim _ _)
  have hSym := empiricalSignLaw.{0} r B hReal hDistinct hE 0 noObservations
    (fun _ j => j.elim0) PUnit id continuous_id punit_zeroEntropy PUnit.unit
    (ν.map ι) atTop le_rfl hJoint
  have hMap := congrArg (Measure.map (Prod.fst : SignVector r × W → SignVector r)) hSym
  have hfst : Measurable (Prod.fst : SignVector r × W → SignVector r) := measurable_fst
  have hIdentity :
      (ν.map ι : Measure (SignVector r × W)).map Prod.fst = (ν : Measure (SignVector r)) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hfst hι.measurable]
    exact Measure.map_id
  rw [hIdentity, Measure.map_smul _ hfst.aemeasurable,
    Measure.map_finset_sum hfst.aemeasurable] at hMap
  refine hMap.trans (congrArg _ (Finset.sum_congr rfl fun s _ => ?_))
  let σ (z : SignVector r × W) : SignVector r × W := (assignSigns s (magnitude z.1), z.2)
  have hσ : Measurable σ :=
    (((continuous_assignSigns s).comp (hMag.comp continuous_fst)).prodMk continuous_snd).measurable
  have hSign : Measurable (assignSigns s) := (continuous_assignSigns s).measurable
  change (((ν.map ι : Measure (SignVector r × W)).map σ).map Prod.fst) =
    (ν.map magnitude : Measure (Fin r → SingleSignSpec.Magnitude)).map (assignSigns s)
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hfst hσ, Measure.map_map (hfst.comp hσ) hι.measurable,
    Measure.map_map hSign hMag.measurable]
  rfl

theorem classicalSigns : classicalSignsStatement.{u} := by
  intro r B hClassical hDistinct
  obtain ⟨hSign, hCond, ⟨μm, hm⟩, μx, hx⟩ :=
    SignExamples.classicalSigns.{u} r B hClassical hDistinct
  exact ⟨hSign, conditionalSigns_of_empiricalLaw hCond,
    ⟨μm, tendsto_prefixLaw hm⟩, ⟨μx, tendsto_prefixLaw hx⟩⟩

theorem parityLiouvilleProperties : parityLiouvillePropertiesStatement := by
  obtain ⟨hBound, hMul, hReal⟩ := SignExamples.parityLiouvilleProperties
  exact ⟨hBound, hMul, hReal, SignExamples.parityLiouvilleCancellation⟩

theorem parityMagnitudeDependence : parityMagnitudeDependenceStatement := by
  obtain ⟨B, hForms, hFactors, hLimit, hRest⟩ := SignExamples.parityMagnitudeDependence
  exact ⟨B, hForms, hFactors, tendsto_prefixLaw hLimit, hRest⟩

theorem parityConditionalSigns : parityConditionalSignsStatement := by
  obtain ⟨B, hForms, hFactors, μ, hLimit, hRest⟩ := SignExamples.parityConditionalSigns
  exact ⟨B, hForms, hFactors, μ, tendsto_prefixLaw hLimit, hRest⟩

theorem positiveTargetZeroLimit : positiveTargetZeroLimitStatement := by
  obtain ⟨hMul, hE, hPos, hBound, hLimit⟩ := SignLaw.positiveTargetZeroLimit
  exact ⟨hMul, hE, hPos, hBound, tendsto_prefixLaw hLimit⟩

theorem zeroMomentNonuniformPhase : zeroMomentNonuniformPhaseStatement :=
  SignLaw.zeroMomentNonuniformPhase

end ShiftLimits.Classical.Signs
