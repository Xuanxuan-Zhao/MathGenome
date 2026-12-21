import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TranslationCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace Specs.GeoEleven.HaarDensity

open DensityDefs DensityMeasure

section Group

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "𝕀" => 𝓘(ℝ, E)

/-- Left translation as a global diffeomorphism. -/
def leftDiffeomorphValue (g : G) : Diffeomorph 𝕀 𝕀 G G ∞ :=
  { toEquiv := Equiv.mulLeft g
    contMDiff_toFun := contMDiff_mul_left
    contMDiff_invFun := contMDiff_mul_left }

/-- The differential of left translation at the specified point. -/
noncomputable def leftDifferentialValue (g x : G) :
    TangentSpace 𝕀 x ≃ₗ[ℝ] TangentSpace 𝕀 (g * x) :=
  ((leftDiffeomorphValue (E := E) g).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

/-- Extend an identity density by pullback along left translation by the inverse point. -/
noncomputable def leftDensityValue (u : DensityValue (TangentSpace 𝕀 (1 : G))) :
    DensityFieldValue (M := G) 𝕀 :=
  fun x => pullbackValue (leftDifferentialValue x⁻¹ x) u

def leftDensityType := type_of% (@leftDensityValue)

def leftDensity_at_oneType : Prop :=
  ∀ u : DensityValue (TangentSpace 𝕀 (1 : G)), leftDensityValue u 1 = u

def leftDensity_invariantType : Prop :=
  ∀ (u : DensityValue (TangentSpace 𝕀 (1 : G))) (g x : G),
    pullbackValue (leftDifferentialValue g x) (leftDensityValue u (g * x)) =
      leftDensityValue u x

def leftDensity_smooth_positiveType : Prop :=
  ∀ u : DensityValue (TangentSpace 𝕀 (1 : G)), IsPositiveValue u →
    SmoothFieldValue 𝕀 (leftDensityValue u) ∧ PositiveFieldValue 𝕀 (leftDensityValue u)

variable [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E]

def existsUnique_leftDensityMeasureType : Prop :=
  ∀ u : DensityValue (TangentSpace 𝕀 (1 : G)), IsPositiveValue u →
    ∃! μ : Measure G, IsDensityMeasure (leftDensityValue u) μ ∧ μ.IsHaarMeasure

def leftHaar_eq_smulType : Prop :=
  ∀ (u : DensityValue (TangentSpace 𝕀 (1 : G))) (μ ν : Measure G),
    IsPositiveValue u → IsDensityMeasure (leftDensityValue u) μ → ν.IsHaarMeasure →
    ∃! c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c • μ

def existsUnique_densityOf_leftHaarType : Prop :=
  ∀ ν : Measure G, ν.IsHaarMeasure →
    ∃! u : DensityValue (TangentSpace 𝕀 (1 : G)),
      IsPositiveValue u ∧ IsDensityMeasure (leftDensityValue u) ν

end Group

section Manifold

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- A smooth positive density is determined by its measure. -/
def density_eq_of_measureType : Prop :=
  ∀ (d u : DensityFieldValue (M := M) 𝓘(ℝ, E)) (μ : Measure M),
    SmoothFieldValue 𝓘(ℝ, E) d → SmoothFieldValue 𝓘(ℝ, E) u →
    PositiveFieldValue 𝓘(ℝ, E) d → PositiveFieldValue 𝓘(ℝ, E) u →
    IsDensityMeasure d μ → IsDensityMeasure u μ → d = u

end Manifold

def leftDensity_at_oneSpec : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    leftDensity_at_oneType (E := E) (G := G)

def leftDensity_invariantSpec : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    leftDensity_invariantType (E := E) (G := G)

def leftDensity_smooth_positiveSpec : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    leftDensity_smooth_positiveType (E := E) (G := G)

def existsUnique_leftDensityMeasureSpec : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E],
    existsUnique_leftDensityMeasureType (E := E) (G := G)

def leftHaar_eq_smulSpec : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E],
    leftHaar_eq_smulType (E := E) (G := G)

def existsUnique_densityOf_leftHaarSpec : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E],
    existsUnique_densityOf_leftHaarType (E := E) (G := G)

def density_eq_of_measureSpec : Prop :=
  ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M],
    density_eq_of_measureType (E := E) (M := M)

end Specs.GeoEleven.HaarDensity
