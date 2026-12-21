import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CharacterProjection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHarmonics

namespace Specs.GeoEleven.D03.ClassFunctionBasis

open _root_.AN06.Groups
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory
open BochnerTranslations CharacterProjection ComplexActions FixedProjection

/-- One trace character for each irreducible unitary class gives a Hilbert basis of the
conjugation-fixed subspace, with the trace character taken as an almost-everywhere class.
The statement holds on second-countable compact Hausdorff groups, in particular on the
underlying groups of compact Lie groups. -/
def characterHilbertBasis : Prop :=
  ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (U : UnitaryRepresentation G (HaarL2 G ℂ)), IsConjugationRepresentation U →
    ∀ (V : UnitaryDual G → Type*)
      [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
      [∀ p, FiniteDimensional ℂ (V p)]
      (ρ : ∀ p, UnitaryRepresentation G (V p)),
      (∀ p, UnitarilyEquivalent (fun g x => ρ p g x) p.representation.act) →
      ∃ B : HilbertBasis (UnitaryDual G) ℂ (fixedSubmodule U),
        ∀ p, ((B p : HaarL2 G ℂ) : G → ℂ) =ᵐ[compactHaar G]
          character (unitaryToRepresentation (ρ p))

end Specs.GeoEleven.D03.ClassFunctionBasis
