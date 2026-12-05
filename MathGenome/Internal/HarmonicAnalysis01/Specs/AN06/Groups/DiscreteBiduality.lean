import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CharacterData

/-! The discrete case of canonical character biduality. -/

namespace Specs.AN06.Groups.DiscreteBiduality

open Topology

universe u

/-- A discrete group's dual identifies with the closed locus of circle-valued
group homomorphisms in the product of circles. -/
def dualProductTopology : Prop :=
  ∀ (A : Type u) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A],
    let coe : PontryaginDual A → (A → Circle) := fun χ a => χ a
    IsClosedEmbedding coe ∧
      Set.range coe = {f | f 1 = 1 ∧ ∀ a b, f (a * b) = f a * f b}

/-- Characters separate points of every discrete abelian group. -/
def charactersSeparatePoints : Prop :=
  ∀ (A : Type u) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    ⦃a b : A⦄, a ≠ b → ∃ χ : PontryaginDual A, χ a ≠ χ b

/-- Evaluation is a topological group isomorphism onto the bidual. -/
def discreteBiduality : Prop :=
  ∀ (A : Type u) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A],
    ∃ e : A ≃ₜ* PontryaginDual (PontryaginDual A),
      ∀ a, e a = Specs.AN06.Groups.bidualEval a

end Specs.AN06.Groups.DiscreteBiduality
