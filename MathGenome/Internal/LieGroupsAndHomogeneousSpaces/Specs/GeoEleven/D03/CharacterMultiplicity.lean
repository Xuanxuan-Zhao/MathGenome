import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHarmonics
import Mathlib.RepresentationTheory.Irreducible

open scoped ComplexConjugate DirectSum

namespace Specs.GeoEleven.D03.CharacterMultiplicity

open ComplexActions MeasureTheory _root_.AN06.Groups

/-- For compact Hausdorff groups, the character pairing computes the dimension
of the intertwining space. The measure is normalized Haar probability. -/
def homFinrankProp : Prop :=
  ∀ {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] [T2Space W] [FiniteDimensional ℂ W]
    (ρ : ContinuousRepresentation G V) (σ : ContinuousRepresentation G W),
    (Module.finrank ℂ (Hom ρ.toRepresentation σ.toRepresentation) : ℂ) =
      ∫ g, character σ.toRepresentation g * conj (character ρ.toRepresentation g)
        ∂compactHaarMeasure G

/-- In every finite direct sum presentation by irreducibles, the count of
summands isomorphic to the given irreducible is its character pairing. -/
def irreducibleMultiplicityProp : Prop :=
  ∀ {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] [T2Space W] [FiniteDimensional ℂ W]
    (ρ : ContinuousRepresentation G V) (σ : ContinuousRepresentation G W)
    [Representation.IsIrreducible ρ.toRepresentation]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, TopologicalSpace (U i)] [∀ i, IsTopologicalAddGroup (U i)]
    [∀ i, ContinuousSMul ℂ (U i)] [∀ i, T2Space (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (τ : ∀ i, ContinuousRepresentation G (U i))
    [∀ i, Representation.IsIrreducible (τ i).toRepresentation],
    RepresentationEquiv σ.toRepresentation
      (Representation.directSum fun i => (τ i).toRepresentation) →
    (Nat.card {i : ι // Nonempty (RepresentationEquiv ρ.toRepresentation
      (τ i).toRepresentation)} : ℂ) =
      ∫ g, character σ.toRepresentation g * conj (character ρ.toRepresentation g)
        ∂compactHaarMeasure G

end Specs.GeoEleven.D03.CharacterMultiplicity
