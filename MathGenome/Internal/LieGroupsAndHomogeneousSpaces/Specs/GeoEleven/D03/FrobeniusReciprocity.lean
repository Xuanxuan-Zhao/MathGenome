import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.FrobeniusHom
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CharacterMultiplicity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HilbertSplitting
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HilbertMultiplicity

open scoped ComplexConjugate ContDiff Manifold

namespace Specs.GeoEleven.D03.FrobeniusReciprocity

open _root_.AN06.Groups MeasureTheory ComplexActions FrobeniusHom InducedModel

universe e g v w u z

/-- Compact Frobenius reciprocity in the equivariant Haar L² model. For an
irreducible source, the multiplicity in every Hilbert decomposition is finite
and is given by the restricted character pairing. -/
def reciprocityAndMultiplicity : Prop :=
  ∀ {E : Type e} {G : Type g} {V : Type v} {W : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (hG : Specs.GeoEleven.LieGroups.RealLieGroupValue E G)
    {H : Subgroup G} (hH : IsClosed (H : Set G))
    (π : UnitaryRepresentation G V) (σ : UnitaryRepresentation H W),
    letI : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    letI : CompleteSpace V := FiniteDimensional.complete ℂ V
    ∃ (ρ : UnitaryRepresentation G (inducedSubspace H σ))
      (_ : CompleteSpace (inducedSubspace H σ)),
      IsInducedLeft ρ ∧
      (∃ equiv : ReciprocityEquiv π ρ, IsReciprocity equiv) ∧
      FiniteDimensional ℂ (IndHom π ρ) ∧
      Nonempty (HilbertDecomposition ρ) ∧
      ∀ D : HilbertDecomposition ρ, π.IsIrreducible →
        Finite (D.copies π) ∧
        D.multiplicity π = (Module.finrank ℂ (IndHom π ρ) : Cardinal) ∧
        (Nat.card (D.copies π) : ℂ) =
          ∫ h : H, character (unitaryToRepresentation σ) h *
            conj (character (unitaryToRepresentation π) (h : G)) ∂compactHaarMeasure H

/-- The reciprocity isomorphism commutes with precomposition on the source. -/
def naturalInSource : Prop := FrobeniusHom.precompositionProp.{g, v, u, w}

/-- The reciprocity isomorphism commutes with induced postcomposition. -/
def naturalInInducingRepresentation : Prop := FrobeniusHom.postcompositionProp.{g, v, w, z}

end Specs.GeoEleven.D03.FrobeniusReciprocity
