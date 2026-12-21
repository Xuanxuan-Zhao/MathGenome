import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CharacterDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

open scoped ContDiff Manifold InnerProductSpace

namespace Specs.GeoEleven.C05.TorusWeightDecomposition
open Classical

open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)


/-- A common orthonormal eigenbasis with smooth circle-valued characters. -/
def exists_weightBasisType : Prop :=
  ∀ {E T V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CommGroup T] [TopologicalSpace T] [T2Space T]
    [SecondCountableTopology T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]
    [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
    ∀ (ρ : AN06.Groups.UnitaryRepresentation T V),
      (∀ v : V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun t => ρ t v)) →
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∃ χ : Fin (Module.finrank ℂ V) → SmoothCharacterValue E T,
          ∀ i, b i ∈ characterWeightSpaceValue (unitaryToRepresentation ρ) (χ i)

/-- The nonzero weight spaces are finite in number and give an orthogonal internal sum. -/
def weightDecompositionType : Prop :=
  ∀ {E T V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CommGroup T] [TopologicalSpace T] [T2Space T]
    [SecondCountableTopology T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]
    [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
    ∀ (ρ : AN06.Groups.UnitaryRepresentation T V),
      (∀ v : V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun t => ρ t v)) →
      let W := characterWeightSpaceValue (E := E) (unitaryToRepresentation ρ)
      Set.Finite {χ | W χ ≠ ⊥} ∧
        OrthogonalFamily ℂ (fun χ => W χ) (fun χ => (W χ).subtypeₗᵢ) ∧
        DirectSum.IsInternal W

/-- The group weight space equals the simultaneous eigenspace for the derived
action, whose value on a fixed vector is the derivative of its orbit map. -/
def mem_weightSpace_iff_derivedType : Prop :=
  ∀ {E T V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CommGroup T] [TopologicalSpace T] [T2Space T]
    [SecondCountableTopology T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]
    [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
    ∀ (ρ : AN06.Groups.UnitaryRepresentation T V),
      (∀ v : V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun t => ρ t v)) →
      ∀ (χ : SmoothCharacterValue E T) (v : V),
        v ∈ characterWeightSpaceValue (unitaryToRepresentation ρ) χ ↔
          ∀ X : TangentSpace 𝓘(ℝ, E) (1 : T),
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun t => ρ t v) 1 X =
              characterDifferentialValue χ X • v

end Specs.GeoEleven.C05.TorusWeightDecomposition
