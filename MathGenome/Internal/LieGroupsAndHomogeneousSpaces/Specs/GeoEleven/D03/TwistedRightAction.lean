import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InducedModel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.BochnerTranslations

namespace Specs.GeoEleven.D03.TwistedRightAction

open _root_.AN06.Groups _root_.AN06.Groups.Haar MeasureTheory
open InducedModel BochnerTranslations

/-- The twisted right action and the restriction of the left regular action
to its closed fixed subspace, in normalized Bochner L². -/
def hilbertInductionActions : Prop :=
  ∀ (L E : Type*) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [CompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : Subgroup L), IsClosed (J : Set L) → ∀ (τ : UnitaryRepresentation J E),
    ∃ (U : UnitaryRepresentation J (HaarL2 L E))
      (left : UnitaryRepresentation L (HaarL2 L E))
      (ρ : UnitaryRepresentation L (inducedSubspace J τ)),
      (∀ j (a : HaarL2 L E), (U j a : L → E) =ᵐ[compactHaar L]
        fun x => τ j (a (x * (j : L)))) ∧
      (∀ l (a : HaarL2 L E), (left l a : L → E) =ᵐ[compactHaar L]
        fun x => a (l⁻¹ * x)) ∧
      (∀ l j a, left l (U j a) = U j (left l a)) ∧
      (∀ a : HaarL2 L E, a ∈ inducedSubspace J τ ↔ ∀ j, U j a = a) ∧
      IsClosed (inducedSubspace J τ : Set (HaarL2 L E)) ∧
      CompleteSpace (inducedSubspace J τ) ∧
      (∀ l (a : inducedSubspace J τ), (ρ l a : HaarL2 L E) = left l a)

end Specs.GeoEleven.D03.TwistedRightAction
