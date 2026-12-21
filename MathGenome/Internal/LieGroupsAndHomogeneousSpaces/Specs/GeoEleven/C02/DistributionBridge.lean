import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeFields
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DifferentialForms

open scoped Manifold ContDiff
open Set SmoothManifolds ModelData AtlasData BundleOperationsData ExteriorDerivativeData
  DistributionData ExteriorData CovectorData

namespace Specs.GeoEleven.DistributionBridge

universe u v

section


/-- A smooth local section of the spanned planes has smooth local coefficients. -/
def localCoefficientsType : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ} (X : Fin k → ((x : M) → TangentSpace 𝓘(ℝ, E) x)),
    (∀ i, Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) (X i)) → (∀ x, LinearIndependent ℝ fun i => X i x) →
    ∀ (U : Set M), IsOpen U → ∀ Y : ((x : M) → TangentSpace 𝓘(ℝ, E) x), Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) Y U →
    (∀ x ∈ U, Y x ∈ Submodule.span ℝ (range fun i => X i x)) →
    ∀ p ∈ U, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ f : Fin k → M → ℝ, (∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i) V) ∧
        ∀ x ∈ V, Y x = ∑ i, f i x • X i x

/-- Pairwise Lie bracket closure of the frame implies closure for all
smooth local sections, including sections on proper open domains. -/
def bracketClosureType : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ} (X : Fin k → ((x : M) → TangentSpace 𝓘(ℝ, E) x)),
    (∀ i, Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) (X i)) → (∀ x, LinearIndependent ℝ fun i => X i x) →
    (∀ i j x, VectorField.mlieBracket 𝓘(ℝ, E) (X i) (X j) x ∈
      Submodule.span ℝ (range fun l => X l x)) →
    ∀ (U : Set M), IsOpen U → ∀ Y Z : ((x : M) → TangentSpace 𝓘(ℝ, E) x), Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) Y U → Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) Z U →
      (∀ x ∈ U, Y x ∈ Submodule.span ℝ (range fun i => X i x)) →
      (∀ x ∈ U, Z x ∈ Submodule.span ℝ (range fun i => X i x)) →
      ∀ x ∈ U, VectorField.mlieBracket 𝓘(ℝ, E) Y Z x ∈
        Submodule.span ℝ (range fun i => X i x)

/-- The spanned planes give an involutive smooth distribution on the
corresponding manifold, with a single cotangent realization for all degrees. -/
def existsDistributionType : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ} (X : Fin k → ((x : M) → TangentSpace 𝓘(ℝ, E) x)),
    (∀ i, Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) (X i)) → (∀ x, LinearIndependent ℝ fun i => X i x) →
    (∀ i j x, VectorField.mlieBracket 𝓘(ℝ, E) (X i) (X j) x ∈
      Submodule.span ℝ (range fun l => X l x)) →
    ∀ {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
      GeoEleven.GenomeAtlas.Matches a S →
      ∃ (C : CotangentBundle S) (B : ∀ d, FormBundle C d)
        (D : SmoothDistribution C k)
        (L : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentData.TangentSpace S x),
        (∀ x, GeoEleven.GenomeTangent.Evaluates x (L x)) ∧
        (∀ x, D.fiber x = Submodule.span ℝ (range fun i => L x (X i x))) ∧
        IsInvolutive D ∧
        (letI := (cotangentSpace C).topology
         ∀ d, (B d).modelEquiv =
           Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates n d)

end
end Specs.GeoEleven.DistributionBridge
