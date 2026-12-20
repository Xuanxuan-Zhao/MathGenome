import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.MinimalSecondVariation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Variation.AreaDensity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Variation.AreaIntegration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Variation.NormalTests
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Divergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Variation.MinimalSecondVariation

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.CurveConnectionData P202.ScalarData
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
open Specs.Geo0702.Variation.MinimalSecondVariation
open Specs.Geo0702.Core.Volume (measureValue)
open MeasureTheory
open scoped CompactlySupported

universe u

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {F : M → N} {i : SmoothImmersion S T F}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

private theorem acceleration_zero_off (G : Geometry i g h) (V : SupportedVariation S T F)
    {K : Set M} (hfixed : ∀ s ∈ V.variation.domain, ∀ p ∉ K, V.variation.map s p = F p)
    {p : M} (hp : p ∉ K) : Specs.Geo0702.Variation.AreaJet.acceleration G V p = 0 := by
  have hacc := NormalTests.accelerationVanishesOff V G.ambientLeviCivita hfixed p hp
  unfold Specs.Geo0702.Variation.AreaJet.acceleration covariantDerivative
  rw [P202.Geometry.CurveCovariantDerivative.covariantDerivativeWithin_eq
    G.ambientLeviCivita (Set.mem_univ 0) uniqueDiffWithinAt_univ hacc]
  exact P202.Geometry.GeodesicCriticalityCorners.cast_tangent_zero
    (S := T) (congrFun V.initial p)

theorem minimalAreaSecondDerivative : MinimalAreaSecondDerivative.{u} := by
  intro n a b M N _ _ S T F i g h G hmin ν V f hvel
  letI := S.topologicalManifold.hausdorff
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let μ := measureValue g
  have hmeasure := Geo0702.Volume.measure_regular g
  letI : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => hmeasure.2.1 K hK⟩
  obtain ⟨C, hC, _⟩ := Geo0702.leviCivita_exists_unique g
  obtain ⟨Y, hY, hdensity⟩ :=
    AreaDensity.relativeAreaDensity_second V ν f hvel hmin C hC
  obtain ⟨K, hK, hKint, hfixed⟩ := V.fixed
  have hYsupport : sectionSupport Y.val ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hpK
    exact hp ((hY p).trans (by rw [acceleration_zero_off G V hfixed hpK, map_zero]))
  obtain ⟨hdivIntegrable, hdivZero⟩ := Geo0702.Divergence.integral_divergence_zero
    g C hC Y (hK.of_isClosed_subset isClosed_closure hYsupport) (hYsupport.trans hKint)
  obtain ⟨q, hq⟩ := AreaData.indexIntegrand_compact ν f
  have hqIntegrable : Integrable (indexIntegrand ν f) μ := hq ▸ q.integrable
  have hqIntegral : (∫ p, indexIntegrand ν f p ∂μ) = indexForm ν f := by
    have hqIndex : indexForm ν f = P202.VolumeData.integral g q :=
      AreaData.indexForm_eq_integral ν f q hq
    rw [hqIndex, ← hq]
    exact hmeasure.2.2 q
  have h₀ : sliceMetric V h 0 = g := AreaData.sliceMetric_initial V G
  have hpoint (p : M) :
      deriv (deriv (fun s => Specs.Geo0702.Variation.AreaIntegration.densityRatio V h s p)) 0 =
        indexIntegrand ν f p + divergence C Y p := by
    have heq : (fun s => Specs.Geo0702.Variation.AreaIntegration.densityRatio V h s p) =
        fun s => Specs.Geo0702.Variation.AreaDensity.relativeAreaDensity V g h s p := by
      funext s
      change Specs.Geo0702.Variation.AreaDensity.relativeAreaDensity V
        (sliceMetric V h 0) h s p = _
      rw [h₀]
    rw [heq]
    exact (hdensity p).deriv
  have harea := (AreaIntegration.affectedAreaSecondDerivative V h).self_of_nhds.2.2.2
  rw [h₀] at harea
  have hIntegral :
      (∫ p, deriv (deriv (fun s =>
        Specs.Geo0702.Variation.AreaIntegration.densityRatio V h s p)) 0 ∂μ) = indexForm ν f := by
    calc
      _ = ∫ p, (indexIntegrand ν f p + divergence C Y p) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = indexForm ν f := by
        rw [integral_add hqIntegrable hdivIntegrable, hqIntegral, hdivZero, add_zero]
  exact hIntegral ▸ harea

theorem normalStability_iff_secondVariation : NormalStabilityIffSecondVariation.{u} := by
  intro n a M N _ _ S T F i g h G hmin ν
  constructor
  · intro hstable V hnormal
    obtain ⟨f, hf, _⟩ := NormalTests.recoverNormalTest ν V hnormal
    rw [(minimalAreaSecondDerivative hmin ν V f hf).deriv]
    exact hstable f
  · intro hsecond f
    obtain ⟨V, _, _, _, hf, _, _⟩ := NormalTests.realizeNormalTest ν f
    have hV := hsecond V (fun p => ⟨f.val.val p, hf p⟩)
    rw [(minimalAreaSecondDerivative hmin ν V f hf).deriv] at hV
    exact hV

end Geo0702.Variation.MinimalSecondVariation
