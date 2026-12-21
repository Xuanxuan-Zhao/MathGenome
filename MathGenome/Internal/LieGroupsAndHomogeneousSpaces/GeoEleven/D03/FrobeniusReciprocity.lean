import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.FrobeniusReciprocity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.FrobeniusHom
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CharacterMultiplicity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HilbertSplitting
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HilbertMultiplicity

open scoped ComplexConjugate ContDiff Manifold

namespace GeoEleven.D03.FrobeniusReciprocity

open AN06.Groups MeasureTheory
open Specs.GeoEleven.D03.FrobeniusHom
open Specs.GeoEleven.D03.InducedModel

/-- Compact Frobenius reciprocity and its character formula for multiplicities
(Result D03.06). -/
theorem reciprocityAndMultiplicity :
    Specs.GeoEleven.D03.FrobeniusReciprocity.reciprocityAndMultiplicity := by
  intro E G V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG H hH π σ
  let : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let : CompleteSpace (inducedSubspace H σ) := inducedSubspace_completeSpace σ
  let ρ := inducedLeft σ
  obtain ⟨equiv, hequiv⟩ := FrobeniusHom.canonicalReciprocity (σ := σ) π hH
  let : FiniteDimensional ℂ (IndHom π ρ) :=
    FiniteDimensional.of_injective equiv.toLinearMap equiv.injective
  refine ⟨ρ, inferInstance, inducedLeft_ae σ, ⟨equiv, hequiv⟩, inferInstance,
    hilbertSplitting hG ρ, ?_⟩
  intro D hπ
  obtain ⟨hfinite, hdim⟩ := hilbertMultiplicity ρ D π hπ
  refine ⟨hfinite, hdim, ?_⟩
  have hcard : Nat.card (D.copies π) = Module.finrank ℂ (IndHom π ρ) := by
    simpa [Nat.card, Specs.GeoEleven.D03.ComplexActions.HilbertDecomposition.multiplicity]
      using congrArg Cardinal.toNat hdim
  let πH := Specs.GeoEleven.D03.ComplexActions.restrictContinuous
    (Specs.GeoEleven.D03.ComplexActions.unitaryToContinuous π)
    (⟨H.subtype, continuous_subtype_val⟩ : H →ₜ* G)
  rw [hcard, equiv.finrank_eq]
  exact CharacterMultiplicity.homFinrank πH
    (Specs.GeoEleven.D03.ComplexActions.unitaryToContinuous σ)

theorem naturalInSource : Specs.GeoEleven.D03.FrobeniusReciprocity.naturalInSource :=
  FrobeniusHom.precomposition

theorem naturalInInducingRepresentation :
    Specs.GeoEleven.D03.FrobeniusReciprocity.naturalInInducingRepresentation :=
  FrobeniusHom.postcomposition

end GeoEleven.D03.FrobeniusReciprocity
