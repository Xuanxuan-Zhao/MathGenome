import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ClassFunctionBasis
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CharacterMultiplicity

namespace Specs.GeoEleven.D03.Characters

universe u v w i s

open _root_.AN06.Groups
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory
open BochnerTranslations (HaarL2)
open FixedProjection (fixedSubmodule)

/-- The basis vectors of the conjugation-invariant space are the trace characters
of the canonical representatives of the finite-dimensional unitary dual. -/
def classFunctionBasisProp : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G],
    ∃ U : UnitaryRepresentation G (HaarL2 G ℂ),
      CharacterProjection.IsConjugationRepresentation U ∧
      (∀ f : HaarL2 G ℂ, f ∈ fixedSubmodule U ↔
        ∀ a : G, (fun g => f (a⁻¹ * g * a)) =ᵐ[compactHaar G] f) ∧
      ∃ B : HilbertBasis (UnitaryDual G) ℂ (fixedSubmodule U),
        ∀ p, ((B p : HaarL2 G ℂ) : G → ℂ) =ᵐ[compactHaar G]
          fun g => Matrix.trace (p.representation g).val

/-- D03.04 for second-countable compact Hausdorff groups, which include compact Lie
groups. The multiplicity is the dimension of the intertwining space from the
irreducible, or equivalently its count in any finite irreducible decomposition. -/
def charactersProp : Prop :=
  classFunctionBasisProp.{u} ∧ CharacterMultiplicity.homFinrankProp.{u, v, w} ∧
    CharacterMultiplicity.irreducibleMultiplicityProp.{u, v, w, i, s}

end Specs.GeoEleven.D03.Characters
