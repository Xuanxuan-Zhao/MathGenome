import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootSpaces
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.RealRootSpace

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.C05.RealRootComparison

open Complexification (space conjugation)
open ComplexLieBaseChange (map)
open AdjointWeights (complexSubalgebra)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RealRootSpace

/-- The point with coefficient `z` associated to a vector of the real Cartan. -/
noncomputable def cartanPoint {D : Type*} [LieRing D] [LieAlgebra ℝ D]
    (A : LieSubalgebra ℝ D) (z : ℂ) : A →ₗ[ℝ] complexSubalgebra A :=
  (((map A.incl).toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ A z)).codRestrict
    ((complexSubalgebra A).toSubmodule.restrictScalars ℝ)
    (fun a => ⟨z ⊗ₜ[ℝ] a, rfl⟩)

/-- The copy of `i A` inside the embedded complexification of `A`. -/
noncomputable def imaginaryCartan {D : Type*} [LieRing D] [LieAlgebra ℝ D]
    (A : LieSubalgebra ℝ D) : Submodule ℝ (complexSubalgebra A) :=
  (cartanPoint A Complex.I).range

/-- The Killing-normalized real root system on the dual of the imaginary Cartan.
The equality of submodules identifies the realization's dual with the dual of
`i (𝔱 ∩ 𝔰)`, preserving the actual coroots and their evaluations. -/
def realRootComparisonType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ D :=
      FiniteDimensional.of_injective
        ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap.comp D.incl.toLinearMap)
        ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective.comp Subtype.val_injective)
    letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    ∀ T : Subgroup G, TorusDefs.IsMaximalTorusValue T →
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
        let C := A.comap D.incl
        let H := complexSubalgebra C
        ∃ d : Realization H,
          realCartan H = imaginaryCartan C ∧
          (∀ α (hα : α ∈ rootSet_value H),
            let h := coroot_value H α
            conjugation D (h : space D) = -(h : space D) ∧
            0 < (killing H h h).re ∧ α h = 2 ∧
            (∀ x : Module.Dual ℝ (realCartan H),
              letI := d.normedAddCommGroup
              letI := d.innerProductSpace
              x ⟨h, Submodule.subset_span ⟨α, hα, rfl⟩⟩ =
                inner ℝ x (LieAlgebrasAndRepresentations.coroot (rootRestriction H α)))) ∧
          (rootSet_value H = ∅ →
            realRoots H = ∅ ∧ imaginaryCartan C = ⊥ ∧ Subsingleton (Module.Dual ℝ (imaginaryCartan C)))

end Specs.GeoEleven.C05.RealRootComparison
