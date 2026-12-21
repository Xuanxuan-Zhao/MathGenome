import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarDensity

open MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace Specs.GeoEleven.HaarModular

open Adjoint (adjointLinearValue)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

/-- The differential of right translation expressed in the left-translation frames. -/
def rightTranslation_in_leftCoordsSpec : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ a x : G,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : G => (x * a)⁻¹ * y) (x * a)).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : G => y * a) x).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : G => x * y) 1)) =
        adjointLinearValue (E := E) a⁻¹

/-- The determinant formula for the Borel right-set modular function. -/
def modularFunction_eq_abs_det_adjoint_invSpec : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    ∀ (μ : @Measure G (borel G)), leftHaarValue μ → ∀ a : G,
      modularFunction_value μ a = |(adjointLinearValue (E := E) a⁻¹).det|

/-- Positivity, continuity and the homomorphism laws. -/
def modularFunction_propertiesSpec : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    ∀ (μ : @Measure G (borel G)), leftHaarValue μ →
      (∀ a, 0 < modularFunction_value μ a) ∧ Continuous (modularFunction_value μ) ∧
      modularFunction_value μ 1 = 1 ∧
      ∀ a b, modularFunction_value μ (a * b) = modularFunction_value μ a * modularFunction_value μ b

/-- Right translation of Borel sets scales their left Haar measure. -/
def measure_rightTranslationSpec : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    ∀ (μ : @Measure G (borel G)), leftHaarValue μ → ∀ (a : G) (s : Set G),
      MeasurableSet s →
      μ ((fun x => x * a) '' s) = ENNReal.ofReal (modularFunction_value μ a) * μ s

/-- The right translation integral formula for real and complex scalars. -/
def integral_rightTranslationSpec : Prop :=
  ∀ {E G 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [RCLike 𝕜],
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    ∀ (μ : @Measure G (borel G)), leftHaarValue μ → ∀ (a : G) (f : G → 𝕜),
      Integrable f μ →
      Integrable (fun x => f (x * a)) μ ∧
      (∫ x, f (x * a) ∂μ) = (modularFunction_value μ a)⁻¹ • ∫ x, f x ∂μ

end Specs.GeoEleven.HaarModular
