import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CharacterData

namespace Specs.AN06.Groups.CompactDiscreteBiduality

universe u

/-- Canonical evaluation is an isomorphism onto the compact-open character
bidual of a discrete or compact Hausdorff abelian topological group. -/
def biduality : Prop :=
  ∀ (G : Type u) [CommGroup G] [TopologicalSpace G],
    (DiscreteTopology G ∨ (IsTopologicalGroup G ∧ T2Space G ∧ CompactSpace G)) →
    ∃ e : G ≃ₜ* PontryaginDual (PontryaginDual G),
      ∀ x, e x = Specs.AN06.Groups.bidualEval x

end Specs.AN06.Groups.CompactDiscreteBiduality
