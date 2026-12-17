import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Zoom
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.Chebyshev
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace ComplexShiftLimits

open NoiseSpec (PartSize fourierMoment)
open NoiseDataSpec MarkExtractionSpec CompensationSpec Compensation
open ZoomSpec (rescaleSize smallScales)
open ShiftLimits.BinIntensitySpec (WeakLimit)

noncomputable section

def zoomIntensity := ZoomSpec.zoomIntensity

def IsZoomNoise := ZoomSpec.IsZoomNoise

private def sizeAtMost (a : ℝ) : Set PartSize := {x | (x : ℝ) ≤ a}

private theorem measurable_sizeAtMost (a : ℝ) : MeasurableSet (sizeAtMost a) :=
  measurableSet_le measurable_subtype_coe measurable_const

private theorem continuous_rescale (a : PartSize) : Continuous (rescaleSize a) :=
  (continuous_const.min (continuous_subtype_val.div_const _)).subtype_mk _

private theorem measurable_rescaleMark (a : PartSize) :
    Measurable (fun z : MarkedPart => (rescaleSize a z.1, z.2)) :=
  ((continuous_rescale a).measurable.comp measurable_fst).prodMk measurable_snd

private theorem rescaleSize_val (a x : PartSize) (hx : (x : ℝ) ≤ (a : ℝ)) :
    (rescaleSize a x : ℝ) = (x : ℝ) / (a : ℝ) :=
  min_eq_right ((div_le_one a.2.1).mpr hx)

open private map_sizeIntensity map_scaled_sizeIntensity boundedSizeDensity realSizeDensity
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel

private def shrinkSize (a x : PartSize) : PartSize :=
  ⟨(a : ℝ) * (x : ℝ), mul_pos a.2.1 x.2.1, by
    calc
      (a : ℝ) * (x : ℝ) ≤ (a : ℝ) * 1 := mul_le_mul_of_nonneg_left x.2.2 a.2.1.le
      _ ≤ 1 := by simpa using a.2.2⟩

private theorem map_shrinkSize (a : PartSize) :
    sizeIntensity.map (shrinkSize a) = sizeIntensity.restrict (sizeAtMost a) := by
  have hsh : Measurable (shrinkSize a) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  have he := MeasurableEmbedding.subtype_coe (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
  apply he.map_injective
  change _ = (sizeIntensity.restrict (Subtype.val ⁻¹' Iic (a : ℝ))).map Subtype.val
  rw [Measure.map_map he.measurable hsh, ← he.restrict_map, map_sizeIntensity]
  change sizeIntensity.map (fun x : PartSize => (a : ℝ) * (x : ℝ)) =
    (volume.withDensity realSizeDensity).restrict (Iic (a : ℝ))
  rw [map_scaled_sizeIntensity a.2.1, restrict_withDensity measurableSet_Iic,
    ← withDensity_indicator measurableSet_Iic]
  congr 1
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) (a : ℝ)
  · have h1 : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans a.2.2⟩
    simp [boundedSizeDensity, realSizeDensity, hx, h1, show x ∈ Iic (a : ℝ) from hx.2]
  · by_cases hle : x ∈ Iic (a : ℝ)
    · have h1 : x ∉ Ioc (0 : ℝ) 1 := fun h => hx ⟨h.1, hle⟩
      simp [boundedSizeDensity, realSizeDensity, hx, h1, hle]
    · simp [boundedSizeDensity, realSizeDensity, hx, hle]

private theorem map_rescaleSize (a : PartSize) :
    (sizeIntensity.restrict (sizeAtMost a)).map (rescaleSize a) = sizeIntensity := by
  have hsh : Measurable (shrinkSize a) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  rw [← map_shrinkSize, Measure.map_map (continuous_rescale a).measurable hsh]
  convert Measure.map_id (μ := sizeIntensity) using 2
  funext x
  apply Subtype.ext
  rw [show ((rescaleSize a ∘ shrinkSize a) x : ℝ) =
    min 1 ((a : ℝ) * (x : ℝ) / (a : ℝ)) from rfl, mul_div_cancel_left₀ _ a.2.1.ne']
  exact min_eq_right x.2.2

private theorem zoomEnergy (a : PartSize) (μ : Measure MarkedPart) :
    angleEnergy (zoomIntensity a μ) =
      ∫⁻ z in {z : MarkedPart | (z.1 : ℝ) ≤ (a : ℝ)},
        ENNReal.ofReal ((z.2 : ℝ) ^ 2) ∂μ := by
  unfold angleEnergy NoiseDataSpec.angleEnergy zoomIntensity ZoomSpec.zoomIntensity
  rw [lintegral_map (by fun_prop) (measurable_rescaleMark a)]

theorem zoomAdmissible : ZoomSpec.zoomAdmissibleStatement := by
  intro μ a hμ
  change IsNoiseIntensity (zoomIntensity a μ)
  refine ⟨?_, (zoomEnergy a μ ▸ setLIntegral_le_lintegral _ _).trans_lt hμ.2⟩
  unfold zoomIntensity ZoomSpec.zoomIntensity
  rw [Measure.map_map measurable_fst (measurable_rescaleMark a)]
  have he : {z : MarkedPart | (z.1 : ℝ) ≤ (a : ℝ)} = Prod.fst ⁻¹' sizeAtMost a := rfl
  rw [he]
  change Measure.map (rescaleSize a ∘ Prod.fst) _ = _
  rw [← Measure.map_map (continuous_rescale a).measurable measurable_fst,
    ← Measure.restrict_map measurable_fst (measurable_sizeAtMost a), hμ.1, map_rescaleSize]

private theorem zoomLaw_map_measurable (J : ProbabilityMeasure Circle) (κ : Kernel PartSize Angle)
    [IsMarkovKernel κ] (Q : MarkedPartition → ℝ)
    (hQ : MemLp Q 2 (markedPartitionLaw 1 κ : Measure MarkedPartition)) :
    AEMeasurable (fun z : Circle × MarkedPartition => 1 * z.1 * Circle.exp (Q z.2))
      ((J : Measure Circle).prod (markedPartitionLaw 1 κ : Measure MarkedPartition)) :=
  (aemeasurable_const.mul measurable_fst.aemeasurable).mul
    (Circle.exp.continuous.measurable.comp_aemeasurable
      (hQ.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

theorem zoomNoiseExistsUnique : ZoomSpec.zoomNoiseExistsUniqueStatement := by
  intro μ a J hμ
  have h := zoomAdmissible μ a hμ
  obtain ⟨κ, hκ, _, hk, _⟩ := markedSample (zoomIntensity a μ) h
  let := hκ
  obtain ⟨Q, hQ⟩ := compensatedSum (zoomIntensity a μ) κ h hk 1 one_pos le_rfl
  refine ⟨rotatedNoiseLaw 1 J κ Q, ⟨κ, hκ, Q, hk, hQ, rfl⟩, ?_⟩
  rintro ρ ⟨η, hη, R, he, hR, rfl⟩
  let := hη
  obtain ⟨hlaw, hQR⟩ := compensatedSumVersion (zoomIntensity a μ) κ η hk he 1 Q R
    one_pos le_rfl hQ hR
  apply ProbabilityMeasure.toMeasure_injective
  rw [show (rotatedNoiseLaw 1 J η R : Measure Circle) =
    ((J : Measure Circle).prod (markedPartitionLaw 1 η : Measure MarkedPartition)).map
      (fun z => 1 * z.1 * Circle.exp (R z.2)) from
        ProbabilityMeasure.toMeasure_map _]
  rw [show (rotatedNoiseLaw 1 J κ Q : Measure Circle) =
    ((J : Measure Circle).prod (markedPartitionLaw 1 κ : Measure MarkedPartition)).map
      (fun z => 1 * z.1 * Circle.exp (Q z.2)) from
        ProbabilityMeasure.toMeasure_map _]
  have heq := congrArg ProbabilityMeasure.toMeasure hlaw
  change (markedPartitionLaw 1 κ : Measure MarkedPartition) =
    (markedPartitionLaw 1 η : Measure MarkedPartition) at heq
  rw [← heq]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hQR] with z hz
  rw [hz]


private theorem tendsto_attachScale {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X] [Nonempty X]
    {νj : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}
    {aj : ℕ → PartSize} {a : PartSize} (hν : Tendsto νj atTop (𝓝 ν))
    (ha : Tendsto aj atTop (𝓝 a)) :
    Tendsto (fun j => (νj j).prod (diracProba (aj j)).toFiniteMeasure) atTop
      (𝓝 (ν.prod (diracProba a).toFiniteMeasure)) := by
  by_cases hz : ν = 0
  · rw [hz, FiniteMeasure.zero_prod]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa [FiniteMeasure.mass_prod, hz] using hν.mass
  · let P (m : FiniteMeasure X) (x : PartSize) :=
      m.normalize.prod (diracProba x)
    have hp : Tendsto (fun j => P (νj j) (aj j)) atTop (𝓝 (P ν a)) :=
      (ProbabilityMeasure.continuous_prod.tendsto _).comp
        ((FiniteMeasure.tendsto_normalize_of_tendsto hν hz).prodMk_nhds
          ((continuous_diracProba.tendsto a).comp ha))
    have he (m : FiniteMeasure X) (x : PartSize) :
        m.prod (diracProba x).toFiniteMeasure = m.mass • (P m x).toFiniteMeasure := by
      apply FiniteMeasure.toMeasure_injective
      change (m : Measure X).prod (diracProba x : Measure PartSize) =
        m.mass • (m.normalize : Measure X).prod (diracProba x : Measure PartSize)
      rw [← Measure.prod_smul_left]
      congr 1
      exact congrArg FiniteMeasure.toMeasure m.self_eq_mass_smul_normalize
    simp_rw [he]
    rw [FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto]
    intro f
    simp only [FiniteMeasure.smul_testAgainstNN_apply, smul_eq_mul]
    exact (hν.mass).mul
      (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp
        ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp hp) f)

-- Adjoin the moving scale as a Dirac mass to make the restriction set fixed.
open private restrictFinite restrict_limit from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex

private theorem weakLimit_movingRestriction {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X] [Nonempty X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {νj : ℕ → Measure X} {ν : Measure X}
    (hfin : ∀ j, IsFiniteMeasure (νj j)) [IsFiniteMeasure ν] (hν : WeakLimit νj ν)
    {aj : ℕ → PartSize} {a : PartSize} (ha : Tendsto aj atTop (𝓝 a))
    {D : Set (X × PartSize)} (hD : MeasurableSet D)
    (hnull : ν ((fun x => (x, a)) ⁻¹' frontier D) = 0)
    {F : X × PartSize → Y} (hF : Continuous F) :
    WeakLimit (fun j => ((νj j).restrict ((fun x => (x, aj j)) ⁻¹' D)).map
        (fun x => F (x, aj j)))
      ((ν.restrict ((fun x => (x, a)) ⁻¹' D)).map (fun x => F (x, a))) := by
  let mj (j : ℕ) : FiniteMeasure X := ⟨νj j, hfin j⟩
  let m : FiniteMeasure X := ⟨ν, inferInstance⟩
  have ht : Tendsto mj atTop (𝓝 m) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hν
  have he (q : FiniteMeasure X) (b : PartSize) :
      (q.prod (diracProba b).toFiniteMeasure : Measure (X × PartSize)) =
        (q : Measure X).map (fun x => (x, b)) := Measure.prod_dirac b
  have hmk (b : PartSize) : Measurable (fun x : X => (x, b)) :=
    measurable_id.prodMk measurable_const
  have hf : (m.prod (diracProba a).toFiniteMeasure : Measure (X × PartSize)) (frontier D) = 0 := by
    rw [he, Measure.map_apply (hmk a) isClosed_frontier.measurableSet]
    exact hnull
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (restrict_limit (tendsto_attachScale ht ha) hD hf) hF)
  have he' (q : FiniteMeasure X) (b : PartSize) :
      (FiniteMeasure.map (restrictFinite (q.prod (diracProba b).toFiniteMeasure) D) F :
        Measure Y) = (((q : Measure X).restrict ((fun x => (x, b)) ⁻¹' D)).map
          (fun x => F (x, b))) := by
    rw [FiniteMeasure.toMeasure_map]
    change (((q.prod (diracProba b).toFiniteMeasure : Measure (X × PartSize)).restrict D).map F) = _
    rw [he, Measure.restrict_map (hmk b) hD,
      Measure.map_map hF.measurable (hmk b)]
    rfl
  rw [show (fun j => (((νj j).restrict ((fun x => (x, aj j)) ⁻¹' D)).map
      (fun x => F (x, aj j)))) = fun j =>
        ((restrictFinite ((mj j).prod (diracProba (aj j)).toFiniteMeasure) D).map F : Measure Y)
    from funext fun j => (he' (mj j) (aj j)).symm]
  change WeakLimit _ (Measure.map _ ((m : Measure X).restrict _))
  rw [← he' m a]
  exact h

open private measurable_includePositive atZero_measurable map_withDensity_comp
  markLimit_fiber sizeIntensity_real_fiber from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction

open private finite_markStrip finite_angleStrip from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation

private def rescaleRectangle (z : Rectangle × PartSize) : Rectangle :=
  (Set.projIcc 0 1 zero_le_one ((z.1.1 : ℝ) / (z.2 : ℝ)), z.1.2)

private theorem continuous_rescaleRectangle : Continuous rescaleRectangle :=
  (continuous_projIcc.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).div
      (continuous_subtype_val.comp continuous_snd) (fun z => z.2.2.1.ne'))).prodMk
    (continuous_snd.comp continuous_fst)

private def rectangleCut : Set (Rectangle × PartSize) :=
  {z | (z.1.1 : ℝ) ≤ (z.2 : ℝ)}

private theorem rectangleCut_closed : IsClosed rectangleCut :=
  isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    (continuous_subtype_val.comp continuous_snd)

private theorem squaredAngle_zoom (a : PartSize) (μ : Measure MarkedPart) :
    ((squaredAngleMeasure μ).restrict {z : Rectangle | (z.1 : ℝ) ≤ (a : ℝ)}).map
      (fun z => rescaleRectangle (z, a)) = squaredAngleMeasure (zoomIntensity a μ) := by
  have hcut : MeasurableSet {z : Rectangle | (z.1 : ℝ) ≤ (a : ℝ)} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const
  let w (z : MarkedPart) := ENNReal.ofReal ((z.2 : ℝ) ^ 2)
  have hw : Measurable w := by unfold w; fun_prop
  have hm := measurable_rescaleMark a
  have hrect : Measurable (fun z : Rectangle => rescaleRectangle (z, a)) :=
    (continuous_rescaleRectangle.comp (continuous_id.prodMk continuous_const)).measurable
  unfold squaredAngleMeasure zoomIntensity ZoomSpec.zoomIntensity
  rw [Measure.restrict_map measurable_includePositive hcut,
    Measure.map_map hrect measurable_includePositive, restrict_withDensity _,
    ← map_withDensity_comp hm _ hw, Measure.map_map measurable_includePositive hm]
  congr 1
  funext z
  refine Prod.ext (Subtype.ext ?_) rfl
  change max 0 (min 1 ((z.1 : ℝ) / (a : ℝ))) = min 1 ((z.1 : ℝ) / (a : ℝ))
  exact max_eq_right (le_min zero_le_one (div_nonneg z.1.2.1.le a.2.1.le))
  exact hcut.preimage measurable_includePositive

private theorem rectangle_boundary_fixed (B : JumpMeasure) (a : PartSize) :
    (((B : Measure Angle).map atZero).restrict {z : Rectangle | (z.1 : ℝ) ≤ (a : ℝ)}).map
      (fun z => rescaleRectangle (z, a)) = (B : Measure Angle).map atZero := by
  have hcut : MeasurableSet {z : Rectangle | (z.1 : ℝ) ≤ (a : ℝ)} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const
  rw [Measure.restrict_map atZero_measurable hcut]
  have hp : atZero ⁻¹' {z : Rectangle | (z.1 : ℝ) ≤ (a : ℝ)} = univ :=
    eq_univ_of_forall fun _ => a.2.1.le
  rw [hp, Measure.restrict_univ, Measure.map_map
    (show Measurable (fun z : Rectangle => rescaleRectangle (z, a)) from
      (continuous_rescaleRectangle.comp (continuous_id.prodMk continuous_const)).measurable)
    atZero_measurable]
  congr 1
  funext θ
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [rescaleRectangle, atZero, Set.projIcc]

private def scaleAmbient (z : (ℝ × Angle) × PartSize) : ℝ × Angle :=
  ((z.1.1 : ℝ) / (z.2 : ℝ), z.1.2)

private theorem continuous_scaleAmbient : Continuous scaleAmbient :=
  ((continuous_fst.comp continuous_fst).div (continuous_subtype_val.comp continuous_snd)
    (fun z => z.2.2.1.ne')).prodMk (continuous_snd.comp continuous_fst)

private def ambientCut (ε : ℝ) : Set ((ℝ × Angle) × PartSize) :=
  {z | ε * (z.2 : ℝ) < z.1.1 ∧ z.1.1 ≤ (z.2 : ℝ)}

private theorem ambientCut_measurable (ε : ℝ) : MeasurableSet (ambientCut ε) :=
  (measurableSet_lt (measurable_const.mul (measurable_subtype_coe.comp measurable_snd))
    (measurable_fst.comp measurable_fst)).inter
    (measurableSet_le (measurable_fst.comp measurable_fst)
      (measurable_subtype_coe.comp measurable_snd))

private theorem ambientStrip_zoom (μ : Measure MarkedPart) (a : PartSize) {δ ε : ℝ}
    (hδε : δ ≤ ε * (a : ℝ)) :
    ((ambientStrip μ δ).restrict ((fun x => (x, a)) ⁻¹' ambientCut ε)).map
      (fun x => scaleAmbient (x, a)) = ambientStrip (zoomIntensity a μ) ε := by
  let c (z : MarkedPart) : ℝ × Angle := ((z.1 : ℝ), z.2)
  have hc : Measurable c := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hm := measurable_rescaleMark a
  have hs : MeasurableSet (markStrip ε) :=
    measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)
  unfold ambientStrip zoomIntensity ZoomSpec.zoomIntensity
  change (((μ.restrict (markStrip δ)).map c).restrict _).map _ =
    ((((μ.restrict _).map (fun z => (rescaleSize a z.1, z.2))).restrict _).map c)
  have hpre : MeasurableSet ((fun x : ℝ × Angle => (x, a)) ⁻¹' ambientCut ε) :=
    (ambientCut_measurable ε).preimage (measurable_id.prodMk measurable_const)
  have hscale : Measurable (fun x : ℝ × Angle => scaleAmbient (x, a)) :=
    (continuous_scaleAmbient.comp (continuous_id.prodMk continuous_const)).measurable
  rw [Measure.restrict_map hc hpre, Measure.restrict_map hm hs,
    Measure.restrict_restrict (hc hpre),
    Measure.restrict_restrict (hm hs),
    Measure.map_map hscale hc,
    Measure.map_map hc hm]
  let E : Set MarkedPart := {z | ε * (a : ℝ) < (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ (a : ℝ)}
  have hleft : c ⁻¹' ((fun x => (x, a)) ⁻¹' ambientCut ε) ∩ markStrip δ = E := by
    ext z
    change (_ ∧ δ < (z.1 : ℝ)) ↔ z ∈ E
    exact ⟨And.left, fun hz => ⟨hz, hδε.trans_lt hz.1⟩⟩
  have hright : (fun z : MarkedPart => (rescaleSize a z.1, z.2)) ⁻¹' markStrip ε ∩
      {z | (z.1 : ℝ) ≤ (a : ℝ)} = E := by
    ext z
    change (ε < (rescaleSize a z.1 : ℝ) ∧ (z.1 : ℝ) ≤ (a : ℝ)) ↔ z ∈ E
    exact ⟨fun hz => ⟨(lt_div_iff₀ a.2.1).mp (rescaleSize_val a z.1 hz.2 ▸ hz.1), hz.2⟩,
      fun hz => ⟨(rescaleSize_val a z.1 hz.2).symm ▸ (lt_div_iff₀ a.2.1).mpr hz.1, hz.2⟩⟩
  rw [hleft, hright]
  apply Measure.map_congr
  have hE : MeasurableSet E := (ambientCut_measurable ε).preimage
    ((measurable_id.prodMk measurable_const).comp hc)
  filter_upwards [ae_restrict_mem hE] with z hz
  change ((z.1 : ℝ) / (a : ℝ), z.2) = ((rescaleSize a z.1 : ℝ), z.2)
  rw [rescaleSize_val a z.1 hz.2]

private theorem ambientStrip_fiber (μ : Measure MarkedPart) (hμ : IsNoiseIntensity μ) (δ c : ℝ) :
    ambientStrip μ δ {z | z.1 = c} = 0 := by
  have hc : Measurable (fun z : MarkedPart => ((z.1 : ℝ), z.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  rw [ambientStrip, Measure.map_apply hc (measurableSet_eq_fun measurable_fst measurable_const)]
  apply le_antisymm ((Measure.restrict_le_self) _ |>.trans_eq ?_) bot_le
  change μ (Prod.fst ⁻¹' {x : PartSize | (x : ℝ) = c}) = 0
  rw [← Measure.map_apply measurable_fst (measurableSet_eq_fun measurable_subtype_coe measurable_const),
    hμ.1, sizeIntensity_real_fiber]

theorem zoomMarkLimits : ZoomSpec.zoomMarkLimitsStatement := by
  intro μj μ B aj a hμ ha hstrip hjfinite hweighted
  change (∀ ε > 0, WeakLimit (fun j => ambientStrip (zoomIntensity (aj j) (μj j)) ε)
    (ambientStrip (zoomIntensity a μ) ε)) ∧ _
  constructor
  · intro ε hε
    let δ := ε * (a : ℝ) / 2
    have hδ : 0 < δ := div_pos (mul_pos hε a.2.1) (by norm_num)
    have hδa : δ < ε * (a : ℝ) := by dsimp [δ]; linarith [mul_pos hε a.2.1]
    have he : ∀ᶠ j in atTop, δ ≤ ε * (aj j : ℝ) :=
      ((continuous_const.mul continuous_subtype_val).tendsto a |>.comp ha).eventually
        (Ioi_mem_nhds hδa) |>.mono fun _ h => h.le
    let : IsFiniteMeasure (μ.restrict (markStrip δ)) := finite_markStrip hμ hδ
    let : IsFiniteMeasure (ambientStrip μ δ) := Measure.isFiniteMeasure_map _ _
    have hc : Continuous (fun z : (ℝ × Angle) × PartSize => z.1.1) :=
      continuous_fst.comp continuous_fst
    have hs : Continuous (fun z : (ℝ × Angle) × PartSize => (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hn : ambientStrip μ δ ((fun x => (x, a)) ⁻¹' frontier (ambientCut ε)) = 0 := by
      apply measure_mono_null _ (measure_union_null
        (ambientStrip_fiber μ hμ δ (ε * (a : ℝ))) (ambientStrip_fiber μ hμ δ (a : ℝ)))
      intro z hz
      have hb := frontier_inter_subset {p | ε * (p.2 : ℝ) < p.1.1}
        {p : (ℝ × Angle) × PartSize | p.1.1 ≤ (p.2 : ℝ)} hz
      rcases hb with hl | hu
      · have hm : Continuous (fun z : (ℝ × Angle) × PartSize => ε * (z.2 : ℝ)) :=
          continuous_const.mul hs
        have hn := frontier_lt_subset_eq hm hc hl.1
        exact Or.inl (Eq.symm (show ε * (a : ℝ) = z.1 from hn))
      · exact Or.inr (show z.1 = (a : ℝ) from frontier_le_subset_eq hc hs hu.2)
    have hw := weakLimit_movingRestriction (hstrip δ hδ).1 (hstrip δ hδ).2 ha
      (ambientCut_measurable ε) hn continuous_scaleAmbient
    rw [ambientStrip_zoom μ a hδa.le] at hw
    intro f
    apply (hw f).congr'
    filter_upwards [he] with j hj
    rw [ambientStrip_zoom (μj j) (aj j) hj]
  · let ν := squaredAngleMeasure μ + (B : Measure Angle).map atZero
    let : IsFiniteMeasure (μ.withDensity (fun z => ENNReal.ofReal ((z.2 : ℝ) ^ 2))) :=
      isFiniteMeasure_withDensity hμ.2.ne
    let : IsFiniteMeasure (squaredAngleMeasure μ) := Measure.isFiniteMeasure_map _ _
    let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure
      (squaredAngleMeasure μ + (B : Measure Angle).map atZero))
    have hn : ν ((fun x => (x, a)) ⁻¹' frontier rectangleCut) = 0 := by
      apply measure_mono_null _ (markLimit_fiber μ B hμ (a : ℝ) a.2.1)
      intro z hz
      exact frontier_le_subset_eq
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd) hz
    have hw := weakLimit_movingRestriction hjfinite hweighted ha rectangleCut_closed.measurableSet hn
      continuous_rescaleRectangle
    have hlim : (ν.restrict ((fun z => (z, a)) ⁻¹' rectangleCut)).map
        (fun z => rescaleRectangle (z, a)) =
        squaredAngleMeasure (zoomIntensity a μ) + (B : Measure Angle).map atZero := by
      change ((squaredAngleMeasure μ + (B : Measure Angle).map atZero).restrict
        {z : Rectangle | (z.1 : ℝ) ≤ (a : ℝ)}).map (fun z => rescaleRectangle (z, a)) = _
      rw [Measure.restrict_add, Measure.map_add _ _
        (show Measurable (fun z : Rectangle => rescaleRectangle (z, a)) from
          (continuous_rescaleRectangle.comp (continuous_id.prodMk continuous_const)).measurable),
        squaredAngle_zoom, rectangle_boundary_fixed]
    rw [hlim] at hw
    intro f
    apply (hw f).congr
    intro j
    dsimp only
    rw [show ((squaredAngleMeasure (μj j)).restrict ((fun z => (z, aj j)) ⁻¹' rectangleCut)).map
      (fun z => rescaleRectangle (z, aj j)) =
      squaredAngleMeasure (zoomIntensity (aj j) (μj j)) from squaredAngle_zoom _ _]
    rfl

open private intensity_eq factorialMeasure_eq simplex select measurable_select oneSlot
  sizeAt_coe ae_partition_parts support_cutoff memLp_angleSum truncation_sub centre_sub tendsto_tailEnergy tailEnergy summable_finite angle_abs_le
  measurable_angleStrip
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation

private def markedAt (i : ℕ) (p : MarkedPartition) : MarkedPart :=
  select 1 (oneSlot.symm i) p 0

private theorem measurable_markedAt (i : ℕ) : Measurable (markedAt i) :=
  (measurable_pi_apply 0).comp (measurable_select 1 (oneSlot.symm i))

private theorem markedAt_parts (p : MarkedPartition)
    (hp : ∀ i, p.1 i ∈ Ioc (0 : ℝ) 1) (i : ℕ) :
    markedAt i p = (⟨p.1 i, hp i⟩, p.2 i) := by
  have h : oneSlot.symm i 0 = i := oneSlot.apply_symm_apply i
  simp only [markedAt, select, h, one_mul]
  exact Prod.ext (Subtype.ext (sizeAt_coe (hp i))) rfl

private theorem markedAt_intensity {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] (hμ : IsNoiseIntensity μ) (hκ : IsNoiseDisintegration μ κ) :
    Measure.sum (fun i => (markedPartitionLaw 1 κ : Measure MarkedPartition).map (markedAt i)) = μ := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let : SigmaFinite sizeIntensity := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  let : SigmaFinite μ := SigmaFinite.of_map μ measurable_fst.aemeasurable
    (hμ.1.symm ▸ inferInstanceAs (SigmaFinite sizeIntensity))
  let e (x : Fin 1 → MarkedPart) := x 0
  have he : Measurable e := measurable_pi_apply 0
  let P := Measure.pi (fun _ : Fin 1 => μ)
  have heP : P.map e = μ := by
    ext D hD
    rw [Measure.map_apply he hD]
    have hpre : e ⁻¹' D = univ.pi (fun _ => D) := by
      ext x
      simp [e, Set.mem_pi, Fin.forall_fin_one]
    rw [hpre, Measure.pi_pi]
    exact Fin.prod_univ_one _
  have hs : P.restrict (simplex 1 1) = P := by
    apply Measure.restrict_eq_self_of_ae_mem
    have hf : μ {z : MarkedPart | (z.1 : ℝ) = 1} = 0 := by
      change μ (Prod.fst ⁻¹' {x : PartSize | (x : ℝ) = 1}) = 0
      rw [← Measure.map_apply measurable_fst
        (measurableSet_eq_fun measurable_subtype_coe measurable_const), hμ.1, sizeIntensity_real_fiber]
    have h := (ae_map_iff he.aemeasurable
      (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const)).mp
      (show ∀ᵐ z : MarkedPart ∂P.map e, (z.1 : ℝ) < 1 from by
        rw [heP]
        apply ae_iff.mpr
        exact measure_mono_null (fun z hz => le_antisymm z.1.2.2 (not_lt.mp hz)) hf)
    simpa [simplex, e, Fin.sum_univ_one] using h
  have hfac := factorialMeasure_eq (intensity_eq hμ hκ) one_pos le_rfl (by decide : 0 < 1)
  change Measure.sum (fun f : Fin 1 ↪ ℕ => ν.map (select 1 f)) = P.restrict (simplex 1 1) at hfac
  ext D hD
  rw [Measure.sum_apply _ hD, ← heP, Measure.map_apply he hD, ← hs, ← hfac,
    Measure.sum_apply _ (he hD)]
  rw [← oneSlot.symm.tsum_eq]
  apply tsum_congr
  intro i
  rw [Measure.map_apply (measurable_markedAt i) hD,
    Measure.map_apply (measurable_select 1 (oneSlot.symm i)) (he hD)]
  rfl

private theorem markedAt_lintegral {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] (hμ : IsNoiseIntensity μ) (hκ : IsNoiseDisintegration μ κ)
    (g : MarkedPart → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, ∑' i, g (markedAt i p) ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)) =
      ∫⁻ z, g z ∂μ := by
  have hgm (i : ℕ) : AEMeasurable (fun p => g (markedAt i p))
      (markedPartitionLaw 1 κ : Measure MarkedPartition) := (hg.comp (measurable_markedAt i)).aemeasurable
  rw [lintegral_tsum hgm, ← markedAt_intensity hμ hκ,
    lintegral_sum_measure]
  exact tsum_congr fun i => (lintegral_map hg (measurable_markedAt i)).symm

private theorem real_enorm_rpow_two (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  calc
    _ = ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]

/-- A strip above a whose count is bounded by C has centered second moment
at most C times its angle energy. -/
private theorem centredStripBound {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] (hμ : IsNoiseIntensity μ) (hκ : IsNoiseDisintegration μ κ)
    {a b : ℝ} (ha : 0 < a) (C : ℕ) (hC : 1 ≤ a * (C + 1 : ℕ)) :
    eLpNorm (fun p => stripAngleSum 1 a b p - angleCentre (μ.restrict (angleStrip a b)))
      2 (markedPartitionLaw 1 κ : Measure MarkedPartition) ≤
      ((C : ℝ≥0∞) * stripEnergy μ a b) ^ (1 / 2 : ℝ) := by
  classical
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let D := angleStrip a b
  let S := stripAngleSum 1 a b
  let f (z : MarkedPart) : ℝ := z.2
  let g := D.indicator f
  have hD : MeasurableSet D := measurable_angleStrip a b
  have hg : Measurable g := (measurable_subtype_coe.comp measurable_snd).indicator hD
  let : IsFiniteMeasure (μ.restrict D) := finite_angleStrip hμ ha
  have hgI : Integrable g μ := (integrable_indicator_iff hD).mpr
    (Integrable.of_bound (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable Real.pi
      (ae_of_all _ fun z : MarkedPart => abs_le.mpr z.2.2))
  have hv := ae_partition_parts 1 κ
  have hpoint : ∀ᵐ p ∂ν, let t (i : ℕ) := g (markedAt i p)
      (Function.support t).Finite ∧ S p = ∑ᶠ i, t i ∧
        S p ^ 2 ≤ (C : ℝ) * ∑ᶠ i, t i ^ 2 := by
    filter_upwards [hv] with p hp
    let t (i : ℕ) := g (markedAt i p)
    have ht (i : ℕ) : t i = if p.1 i ∈ Ioc a b then (p.2 i : ℝ) else 0 := by
      simp [t, g, D, angleStrip, f, markedAt_parts p hp.1 i, Set.indicator]
    have hfinite : (Function.support t).Finite :=
      support_cutoff 1 a ha p t (fun i hi => by
        have hle : (p.1 i : ℝ) ≤ a := by simpa using hi
        exact (ht i).trans (ite_eq_right fun h => (not_lt_of_ge hle) h.1))
    let I := hfinite.toFinset
    have hI : Function.support t ⊆ I := by simp [I]
    have hsq : Function.support (fun i => t i ^ 2) ⊆ I :=
      fun i hi => hI (fun hz => hi (by simp [hz]))
    have hS : S p = ∑ᶠ i, t i := by simp [S, stripAngleSum, ht]
    have hpart : Summable (fun i => p.1 i) := by
      have hm := (lp.memℓp p.1).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
      exact hm.congr fun i => by simpa using Real.norm_of_nonneg (hp.1 i).1.le
    have hcard : (I.card : ℝ) ≤ C := by
      by_contra! hlt
      have hcard' : C < I.card := by exact_mod_cast hlt
      have hne : I.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard')
      have hsum : ∑ _i ∈ I, a < ∑ i ∈ I, p.1 i := by
        apply Finset.sum_lt_sum_of_nonempty hne
        intro i hi
        have he : t i ≠ 0 := hfinite.mem_toFinset.mp hi
        exact (show p.1 i ∈ Ioc a b from by
          by_contra h
          exact he ((ht i).trans (ite_eq_right h))).1
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum
      have hh := hsum.trans_le ((hpart.sum_le_tsum I (fun i _ => (hp.1 i).1.le)).trans_eq hp.2)
      have hcount : ((C + 1 : ℕ) : ℝ) ≤ I.card := by exact_mod_cast Nat.succ_le_of_lt hcard'
      exact (not_lt_of_ge hC) ((mul_le_mul_of_nonneg_left hcount ha.le).trans_lt
        (by simpa [mul_comm] using hh))
    refine ⟨hfinite, hS, ?_⟩
    rw [hS, finsum_eq_sum_of_support_subset t hI, finsum_eq_sum_of_support_subset _ hsq]
    exact (sq_sum_le_card_mul_sum_sq (s := I) (f := t)).trans
      (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun i _ => sq_nonneg (t i)))
  have hS : MemLp S 2 ν := by
    refine MemLp.ae_eq ?_ (memLp_angleSum (κ := κ) (s := 1) zero_le_one ha (Ioc a b) measurableSet_Ioc
      (fun _ hx => hx.1) Subtype.val measurable_subtype_coe Real.pi_pos.le angle_abs_le)
    exact ae_of_all _ fun p => by
      unfold S stripAngleSum
      apply congrArg finsum
      funext i
      by_cases h : 1 * p.1 i ∈ Ioc a b
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h]
  have hmean : ∫ p, S p ∂ν = angleCentre (μ.restrict D) := by
    have hparts : ∀ᵐ p ∂ν, S p = ∑' i, g (markedAt i p) := hpoint.mono fun p hp =>
      hp.2.1.trans (tsum_eq_finsum (L := SummationFilter.unconditional ℕ) hp.1).symm
    have he (i : ℕ) : AEMeasurable (fun p => ‖g (markedAt i p)‖ₑ) ν :=
      (hg.comp (measurable_markedAt i)).enorm.aemeasurable
    have hf (i : ℕ) : AEStronglyMeasurable (fun p => g (markedAt i p)) ν :=
      (hg.comp (measurable_markedAt i)).aestronglyMeasurable
    have hfin : (∑' i, ∫⁻ p, ‖g (markedAt i p)‖ₑ ∂ν) ≠ ∞ := by
      rw [← lintegral_tsum he]
      exact ((markedAt_lintegral hμ hκ _ hg.enorm).trans_lt hgI.hasFiniteIntegral).ne
    rw [integral_congr_ae hparts, integral_tsum hf hfin]
    calc
      _ = ∑' i, ∫ z, g z ∂ν.map (markedAt i) := tsum_congr fun i =>
        (integral_map (measurable_markedAt i).aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ z, g z ∂μ := by
        conv_rhs => rw [← markedAt_intensity hμ hκ]
        exact (integral_sum_measure (by rwa [markedAt_intensity hμ hκ])).symm
      _ = _ := integral_indicator hD
  have hsq : (∫⁻ p, ENNReal.ofReal (S p ^ 2) ∂ν) ≤ (C : ℝ≥0∞) * stripEnergy μ a b := by
    let w (z : MarkedPart) := ENNReal.ofReal (g z ^ 2)
    have hw : Measurable w := (hg.pow_const 2).ennreal_ofReal
    calc
      _ ≤ ∫⁻ p, (C : ℝ≥0∞) * ∑' i, w (markedAt i p) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hpoint] with p hp
        have hfs : (Function.support (fun i => g (markedAt i p) ^ 2)).Finite :=
          hp.1.subset fun i hi hz => hi (by simp [hz])
        have hb := hp.2.2
        change S p ^ 2 ≤ (C : ℝ) * ∑ᶠ i, g (markedAt i p) ^ 2 at hb
        rw [← tsum_eq_finsum (L := SummationFilter.unconditional ℕ) hfs] at hb
        unfold w
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg (g (markedAt i p))) (summable_finite _ hfs),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg C)]
        exact ENNReal.ofReal_le_ofReal hb
      _ = (C : ℝ≥0∞) * ∫⁻ z, w z ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top C), markedAt_lintegral hμ hκ w hw]
      _ = _ := by
        congr 1
        rw [stripEnergy, ← lintegral_indicator hD]
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ D <;> simp [w, g, hz, f]
  have hCen : MemLp (fun p => S p - angleCentre (μ.restrict D)) 2 ν :=
    hS.sub (memLp_const _)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hCen.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  simp only [real_enorm_rpow_two]
  calc
    _ = evariance S ν := by
      rw [evariance_eq_lintegral_ofReal, hmean]
    _ ≤ ∫⁻ p, ENNReal.ofReal (S p ^ 2) ∂ν := by
      rw [evariance_def' hS.aestronglyMeasurable]
      apply tsub_le_self.trans_eq
      apply lintegral_congr
      intro p
      exact (ENNReal.rpow_natCast ‖S p‖ₑ 2).symm.trans (real_enorm_rpow_two (S p))
    _ ≤ _ := hsq

private theorem tendsto_halfStripEnergy {μ : Measure MarkedPart} (hμ : IsNoiseIntensity μ) :
    Tendsto (fun b => stripEnergy μ b (1 / 2)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
  let w (z : MarkedPart) := ENNReal.ofReal ((z.2 : ℝ) ^ 2)
  have hw : Measurable w := by unfold w; fun_prop
  have hnull : μ {z : MarkedPart | (z.1 : ℝ) = 1 / 2} = 0 := by
    change μ (Prod.fst ⁻¹' {x : PartSize | (x : ℝ) = 1 / 2}) = 0
    rw [← Measure.map_apply measurable_fst (measurableSet_eq_fun measurable_subtype_coe measurable_const),
      hμ.1, sizeIntensity_real_fiber]
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[<] (1 / 2 : ℝ)) (F := fun b => (angleStrip b (1 / 2)).indicator w) (f := fun _ => 0) w
    (Eventually.of_forall fun b => hw.indicator (measurable_angleStrip b _))
    (Eventually.of_forall fun _ => ae_of_all _ (indicator_le_self' (fun _ _ => bot_le)))
    hμ.2.ne ?_
  · simpa only [lintegral_indicator (measurable_angleStrip _ _), lintegral_zero, stripEnergy, w] using h
  · filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    change (z.1 : ℝ) ≠ 1 / 2 at hz
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hz with hl | hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hl)] with b hb
      have hn : z ∉ angleStrip b (1 / 2) := fun hm => (not_lt_of_ge hb.le) hm.1
      exact (indicator_of_notMem hn _).symm
    · exact Eventually.of_forall fun _ => (indicator_of_notMem
        (show z ∉ angleStrip _ (1 / 2) from fun hm => hu.not_ge hm.2) _).symm

/-- Extend the strict lower-strip bound to the half-size cutoff using its null fiber. -/
private theorem halfLowerBound {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] (hμ : IsNoiseIntensity μ) (hκ : IsNoiseDisintegration μ κ)
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
    eLpNorm (fun p => centredAngleSum μ 1 δ p - centredAngleSum μ 1 (1 / 2) p)
      2 (markedPartitionLaw 1 κ : Measure MarkedPartition) ≤ angleEnergy μ ^ (1 / 2 : ℝ) := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let A := centredAngleSum μ 1
  have hE := tendsto_halfStripEnergy hμ
  have hm : Tendsto (fun b : ℝ => 3 * stripEnergy μ b (1 / 2)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 3) hE (Or.inr (by norm_num))
  have ht : Tendsto (fun b : ℝ => angleEnergy μ ^ (1 / 2 : ℝ) +
      (3 * stripEnergy μ b (1 / 2)) ^ (1 / 2 : ℝ)) (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (angleEnergy μ ^ (1 / 2 : ℝ))) := by
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      tendsto_const_nhds.add ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _ |>.comp hm)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := Iio (1 / 2 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hδhalf),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2))]
    with b hb hδb hb₀
  have hhigh : eLpNorm (fun p => A b p - A (1 / 2) p) 2 ν ≤
      (3 * stripEnergy μ b (1 / 2)) ^ (1 / 2 : ℝ) := by
    have hpos : 0 < b := (by norm_num : (0 : ℝ) < 1 / 3).trans hb₀
    have he : (fun p => A b p - A (1 / 2) p) =
        fun p => stripAngleSum 1 b (1 / 2) p - angleCentre (μ.restrict (angleStrip b (1 / 2))) := by
      funext p
      change (truncatedAngleSum 1 b p - angleCentre (μ.restrict (markStrip b))) -
        (truncatedAngleSum 1 (1 / 2) p - angleCentre (μ.restrict (markStrip (1 / 2)))) = _
      rw [sub_sub_sub_comm, truncation_sub 1 b (1 / 2) hpos hb.le p, centre_sub hμ hpos hb.le]
    rw [he]
    exact centredStripBound hμ hκ hpos 3 (by change 1 ≤ b * 4; linarith [show 1 / 3 < b from hb₀])
  have hlow : eLpNorm (fun p => A δ p - A b p) 2 ν ≤ angleEnergy μ ^ (1 / 2 : ℝ) := by
    rw [show eLpNorm (fun p => A δ p - A b p) 2 ν = stripEnergy μ δ b ^ (1 / 2 : ℝ)
      from cutoffDifference μ κ hμ hκ 1 δ b one_pos le_rfl hδ hδb.le hb]
    exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) (by norm_num)
  have he : (fun p => A δ p - A b p) + (fun p => A b p - A (1 / 2) p) =
      (fun p => A δ p - A (1 / 2) p) := by
    funext p
    change A δ p - A b p + (A b p - A (1 / 2) p) = _
    abel
  have ht := eLpNorm_add_le (μ := ν) (f := fun p => A δ p - A b p)
    (g := fun p => A b p - A (1 / 2) p) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [he] at ht
  exact ht.trans (add_le_add hlow hhigh)

private theorem compensatedNormBound {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] (hμ : IsNoiseIntensity μ) (hκ : IsNoiseDisintegration μ κ)
    {Q : MarkedPartition → ℝ} (hQ : IsCompensatedPartitionSum μ 1 κ Q) :
    eLpNorm Q 2 (markedPartitionLaw 1 κ : Measure MarkedPartition) ≤
      angleEnergy μ ^ (1 / 2 : ℝ) + angleEnergy μ ^ (1 / 2 : ℝ) := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let A := centredAngleSum μ 1
  let b : ℝ := 1 / 2
  let C := angleEnergy μ ^ (1 / 2 : ℝ) + angleEnergy μ ^ (1 / 2 : ℝ)
  have hb : 0 < b := by norm_num [b]
  have hcut (δ : ℝ) (hδ : 0 < δ) (hδb : δ < b) : eLpNorm (A δ) 2 ν ≤ C := by
    calc
      _ ≤ eLpNorm (A b) 2 ν + eLpNorm (fun p => A δ p - A b p) 2 ν := by
        have hf : A b + (fun p => A δ p - A b p) = A δ := by
          funext p
          change A b p + (A δ p - A b p) = A δ p
          abel
        simpa only [hf] using
          (eLpNorm_add_le (μ := ν) (f := A b) (g := fun p => A δ p - A b p)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      _ ≤ C := by
        apply add_le_add ?_ (halfLowerBound hμ hκ hδ hδb)
        have h := centredStripBound hμ hκ (a := b) (b := 1) hb 1 (by norm_num [b])
        have he : angleStrip b 1 = NoiseDataSpec.markStrip b := by
          ext z
          exact ⟨And.left, fun hz => ⟨hz, z.1.2.2⟩⟩
        have hs : A b =ᵐ[ν] fun p => stripAngleSum 1 b 1 p - angleCentre (μ.restrict (angleStrip b 1)) := by
          filter_upwards [ae_partition_parts 1 κ] with p hp
          rw [he]
          change truncatedAngleSum 1 b p - _ = stripAngleSum 1 b 1 p - _
          congr 1
          unfold truncatedAngleSum NoiseDataSpec.truncatedAngleSum stripAngleSum
          congr 1
          funext i
          simp [hp.1 i |>.2]
        rw [eLpNorm_congr_ae hs]
        refine h.trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
        simpa only [Nat.cast_one, one_mul] using
          (show stripEnergy μ b 1 ≤ angleEnergy μ from
            lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))
  have ht : Tendsto (fun δ => C + eLpNorm (fun p => A δ p - Q p) 2 ν)
      (𝓝[>] (0 : ℝ)) (𝓝 C) := by simpa using tendsto_const_nhds.add hQ.2
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with δ hδ hd
  have hδb : δ < b := hd
  have hq := eLpNorm_sub_le (μ := ν) (f := A δ) (g := fun p => A δ p - Q p)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hfun : A δ - (fun p => A δ p - Q p) = Q := by ext p; simp
  rw [hfun] at hq
  exact hq.trans (add_le_add (hcut δ hδ hδb) le_rfl)

open private continuousCircleCharacter circleCharacter_exp tendsto_fourierMoment
  tendsto_of_fourierMoments from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw

private theorem character_exp_bound (b : ℤ) (y : ℝ) :
    ‖(Circle.exp y : ℂ) ^ b - 1‖ ≤ (2 * ‖(b : ℂ)‖) * ‖y‖ := by
  let w := (b : ℂ) * (y : ℂ) * Complex.I
  have hn : ‖w‖ = ‖(b : ℂ)‖ * ‖y‖ := by simp [w]
  rw [circleCharacter_exp]
  change ‖Complex.exp w - 1‖ ≤ _
  by_cases h : ‖w‖ ≤ 1
  · convert Complex.norm_exp_sub_one_le h using 1
    rw [hn]; ring
  · have hc : ‖Complex.exp w‖ = 1 := by
      rw [← circleCharacter_exp, ← Circle.coe_zpow, Circle.norm_coe]
    calc
      _ ≤ ‖Complex.exp w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [hc, norm_one, mul_assoc, ← hn]; linarith

private theorem zoomLaw_fourier_bound (J : ProbabilityMeasure Circle) (κ : Kernel PartSize Angle)
    [IsMarkovKernel κ] (Q : MarkedPartition → ℝ)
    (hQ : MemLp Q 2 (markedPartitionLaw 1 κ : Measure MarkedPartition)) (b : ℤ) :
    ‖fourierMoment (rotatedNoiseLaw 1 J κ Q) b - fourierMoment J b‖ₑ ≤
      ENNReal.ofReal (2 * ‖(b : ℂ)‖) * eLpNorm Q 2 (markedPartitionLaw 1 κ : Measure MarkedPartition) := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let P := (J : Measure Circle).prod ν
  let F (z : Circle × MarkedPartition) := 1 * z.1 * Circle.exp (Q z.2)
  let χ (z : Circle) : ℂ := (z : ℂ) ^ b
  have hχ : Continuous χ := continuousCircleCharacter b
  have hF : AEMeasurable F P := zoomLaw_map_measurable J κ Q hQ
  have hn (z : Circle) : ‖χ z‖ = 1 := by
    change ‖(z : ℂ) ^ b‖ = 1
    rw [← Circle.coe_zpow, Circle.norm_coe]
  have hi₁ : Integrable (χ ∘ F) P :=
    Integrable.of_bound (hχ.measurable.comp_aemeasurable hF).aestronglyMeasurable 1
      (ae_of_all _ fun z => (hn (F z)).le)
  have hi₂ : Integrable (χ ∘ Prod.fst) P :=
    Integrable.of_bound (hχ.measurable.comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun z => (hn z.1).le)
  have he : fourierMoment (rotatedNoiseLaw 1 J κ Q) b = ∫ z, χ (F z) ∂P :=
    integral_map hF hχ.aestronglyMeasurable
  have hj : fourierMoment J b = ∫ z : Circle × MarkedPartition, χ z.1 ∂P :=
    calc
      _ = ∫ z, χ z ∂P.map Prod.fst := by
        simp [P]
        rfl
      _ = _ := integral_map measurable_fst.aemeasurable hχ.aestronglyMeasurable
  rw [he, hj]
  change ‖(∫ z, (χ ∘ F) z ∂P) - (∫ z, (χ ∘ Prod.fst) z ∂P)‖ₑ ≤ _
  rw [← integral_sub hi₁ hi₂]
  apply (enorm_integral_le_lintegral_enorm _).trans
  calc
    _ ≤ ∫⁻ z : Circle × MarkedPartition, ENNReal.ofReal (2 * ‖(b : ℂ)‖) * ‖Q z.2‖ₑ ∂P := by
      apply lintegral_mono
      intro z
      have hz : χ (F z) - χ z.1 = χ z.1 * ((Circle.exp (Q z.2) : ℂ) ^ b - 1) := by
        simp [χ, F, mul_zpow, mul_sub]
      change ‖χ (F z) - χ z.1‖ₑ ≤ ENNReal.ofReal (2 * ‖(b : ℂ)‖) * ‖Q z.2‖ₑ
      rw [← ofReal_norm, hz, norm_mul, hn, one_mul, ← ofReal_norm (Q z.2),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (character_exp_bound b (Q z.2))
    _ = ENNReal.ofReal (2 * ‖(b : ℂ)‖) * eLpNorm Q 1 ν := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm hQ.aestronglyMeasurable]
      congr 1
      have hf₂ : AEMeasurable (fun p => ‖Q p‖ₑ) (P.map Prod.snd) := by
        simpa [P] using hQ.aemeasurable.enorm
      have hmap := lintegral_map' hf₂ measurable_snd.aemeasurable
      simpa [P] using hmap.symm
    _ ≤ _ := by
      gcongr
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

theorem zoomSmallLimit : ZoomSpec.zoomSmallLimitStatement := by
  intro μ B J ρ hμ hJ hρ
  have hE : Tendsto (fun a : PartSize => angleEnergy (zoomIntensity a μ)) smallScales (𝓝 0) := by
    simp_rw [zoomEnergy]
    exact (tendsto_tailEnergy hμ).comp (show Tendsto (Subtype.val : PartSize → ℝ)
      smallScales (𝓝 0) from map_comap_le.trans nhdsWithin_le_nhds)
  have hpow : Tendsto (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)
  have hF (b : ℤ) : Tendsto (fun a => fourierMoment (ρ a) b) smallScales
      (𝓝 (fourierMoment J b)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hB : Tendsto (fun a : PartSize => ENNReal.ofReal (2 * ‖(b : ℂ)‖) *
        (angleEnergy (zoomIntensity a μ) ^ (1 / 2 : ℝ) +
          angleEnergy (zoomIntensity a μ) ^ (1 / 2 : ℝ))) smallScales (𝓝 0) := by
      have ha := (hpow.comp hE).add (hpow.comp hE)
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * ‖(b : ℂ)‖)) ha (Or.inr ENNReal.ofReal_ne_top)
    have ht : Tendsto (fun a : PartSize => ‖fourierMoment (ρ a) b - fourierMoment J b‖ₑ)
        smallScales (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le)
      intro a
      obtain ⟨κ, hκ, Q, hk, hQ, hr⟩ := hρ a
      let := hκ
      dsimp only
      rw [hr]
      exact (zoomLaw_fourier_bound J κ Q hQ.1 b).trans
        (mul_le_mul' le_rfl (compensatedNormBound (zoomAdmissible μ a hμ) hk hQ))
    simpa only [dist_eq_norm, Function.comp_def, ENNReal.toReal_zero, toReal_enorm] using (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp ht
  refine ⟨tendsto_of_fourierMoments hF, fun b => ⟨?_, ?_⟩⟩
  · rw [hJ b]
    exact Complex.exp_ne_zero _
  · have hne : NoiseSpec.fourierMoment J b ≠ 0 := by rw [hJ b]; exact Complex.exp_ne_zero _
    exact (hF b).eventually (isOpen_compl_singleton.mem_nhds hne)

end
end ComplexShiftLimits
