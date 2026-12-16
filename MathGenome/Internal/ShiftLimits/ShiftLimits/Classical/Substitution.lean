import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Substitution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCoordinateSteps
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDensity
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest

open MeasureTheory Set Filter
open scoped Function Topology

namespace ShiftLimits.Classical.Substitution

open Specs.ShiftLimits.Classical.Substitution

universe u v

theorem monotoneSubstitution : MonotoneSubstitution := OrdinaryV89.monotoneSubstitution

theorem intervalImageLength : IntervalImageLength := OrdinaryV89.intervalImageLength

theorem openSubstitution : OpenSubstitution := OrdinaryV89.openSubstitution

theorem oneCoordinateSubstitution : OneCoordinateSubstitution := OrdinaryV89.oneCoordinateSubstitution

theorem localFactorization : LocalFactorization.{u} :=
  OrdinaryV89.ApCoordinateSteps.localFactorization

theorem localDiffeomorphismFactorization : LocalDiffeomorphismFactorization.{u} :=
  OrdinaryV89.ApCoordinateSteps.localDiffeomorphismFactorization

theorem chartMetricComparison : ChartMetricComparison := by
  intro d e p hp he hInv
  have hSource := e.open_source.mem_nhds hp
  have hTarget := e.open_target.mem_nhds (e.map_source hp)
  have hForward := (he p hp).contDiffAt hSource
  obtain ⟨K, S, hS, hLip⟩ := hForward.exists_lipschitzOnWith
  obtain ⟨L, T, hT, hLipInv⟩ :=
    ((hInv _ (e.map_source hp)).contDiffAt hTarget).exists_lipschitzOnWith
  have hPreimage : e ⁻¹' T ∈ 𝓝 p := hForward.continuousAt hT
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hSource hS) hPreimage)
  refine ⟨r, K, L, hr, hBall.trans (inter_subset_left.trans inter_subset_left),
    hLip.mono (hBall.trans (inter_subset_left.trans inter_subset_right)), hLipInv.mono ?_⟩
  exact image_subset_iff.mpr (hBall.trans inter_subset_right)

theorem monotoneBochnerSubstitution : MonotoneBochnerSubstitution := by
  intro B _ _ I E F D hmono hD hE hEI g
  have hInj := (hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn).mono hEI
  have hDeriv (x : ℝ) (hx : x ∈ E) : HasDerivWithinAt F (D x) E x :=
    (hD x (hEI hx)).mono hEI
  exact ⟨integrableOn_image_iff_integrableOn_abs_deriv_smul hE hDeriv hInj g,
    integral_image_eq_integral_abs_deriv_smul hE hDeriv hInj g⟩

theorem openBochnerSubstitution : OpenBochnerSubstitution := by
  intro d B _ _ U E F hU hF hInj hE hEU g
  have hDeriv (x : Fin d → ℝ) (hx : x ∈ E) : HasFDerivWithinAt F (fderiv ℝ F x) E x :=
    ((hF.differentiableOn (by simp) x (hEU hx)).differentiableAt
      (hU.mem_nhds (hEU hx))).hasFDerivAt.hasFDerivWithinAt
  exact ⟨integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hE hDeriv (hInj.mono hEU) g,
    integral_image_eq_integral_abs_det_fderiv_smul volume hE hDeriv (hInj.mono hEU) g⟩

theorem chartDensity : ChartDensity := OrdinaryV89.chartDensity

theorem metricDensity : MetricDensity := OrdinaryV89.metricDensity

theorem halfSpaceDensity : HalfSpaceDensity := OrdinaryV89.halfSpaceDensityFromMetric

theorem halfSpaceJacobian : HalfSpaceJacobian := OrdinaryV89.halfSpaceJacobian

theorem halfSpaceOverlap : HalfSpaceOverlap := OrdinaryV89.halfSpaceOverlap

theorem quotientVolume : QuotientVolume.{u, v} := OrdinaryV89.quotientVolume

open Specs.OrdinaryV89
open LocalUniformity.Eisenstein
open ZQuotientSpec ZHeightTestSpec
open private projection_chart projection_on_upper from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest

theorem luHalfSpaceVolume : LUHalfSpaceVolume := by
  change (densityMeasure Specs.OrdinaryV89.halfSpaceDensity).restrict upperHalfSpace =
    Hyperbolic.hyperbolicVolume
  have hOpen : IsOpen upperHalfSpace := isOpen_lt continuous_const (continuous_apply _)
  rw [densityMeasure, restrict_withDensity hOpen.measurableSet]
  simp only [Hyperbolic.hyperbolicVolume, Specs.OrdinaryV89.halfSpaceDensity, height, one_div]
  rfl

theorem luQuotientVolume : LUQuotientVolume := by
  classical
  intro H m hGeom
  obtain ⟨μ, hμ⟩ := ZHeightTest.quotient_volume H m hGeom
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  let : MeasurableSpace (OrbitSpace H) := borel _
  let : BorelSpace (OrbitSpace H) := ⟨rfl⟩
  have hCharts := hGeom.2.2.1
  let : SecondCountableTopology (OrbitSpace H) := hCharts.2.1
  choose U hpU hoU huU hiU himU using projection_chart H hCharts
  have hCover : (univ : Set (OrbitSpace H)) ⊆ ⋃ p, projection H '' U p := by
    intro z _
    obtain ⟨p, rfl⟩ := Quot.mk_surjective z
    exact mem_iUnion.mpr ⟨p, p.val, hpU p, projection_on_upper H _ p.property⟩
  have : Nonempty Upper := ⟨⟨fun _ => 1, by norm_num [Hyperbolic.upper]⟩⟩
  obtain ⟨idx, hSubcover⟩ :=
    isLindelof_univ.indexed_countable_subcover (fun p => projection H '' U p) himU hCover
  let C : ℕ → Set (OrbitSpace H) := fun n => projection H '' U (idx n)
  have hC (n : ℕ) : MeasurableSet (C n) := (himU (idx n)).measurableSet
  have hEq (n : ℕ) : ν.restrict (C n) = μ.restrict (C n) :=
    (hν _ (hoU _) (huU _) (hiU _)).symm.trans (hμ _ (hoU _) (huU _) (hiU _))
  have hAll : ⋃ n, disjointed C n = univ :=
    iUnion_disjointed.trans (subset_antisymm (subset_univ _) hSubcover)
  have hPiece (n : ℕ) : ν.restrict (disjointed C n) = μ.restrict (disjointed C n) := by
    rw [← Measure.restrict_restrict_of_subset (disjointed_subset C n), hEq,
      Measure.restrict_restrict_of_subset (disjointed_subset C n)]
  have hPartition (η : Measure (OrbitSpace H)) :
      η = Measure.sum (fun n => η.restrict (disjointed C n)) :=
    calc
      η = η.restrict (⋃ n, disjointed C n) := by rw [hAll, Measure.restrict_univ]
      _ = _ := Measure.restrict_iUnion (disjoint_disjointed C) (MeasurableSet.disjointed hC)
  exact (hPartition ν).trans ((congrArg Measure.sum (funext hPiece)).trans (hPartition μ).symm)

end ShiftLimits.Classical.Substitution
