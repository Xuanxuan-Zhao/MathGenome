import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredZeroCore

open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.StructuredPerturbationSpec
open BordismSpec SpaceBridge FramedCollapseSpec StructuredZeroSpec

def approximation : Prop := StructuredZeroSpec.approximation

def perturbSlab : Prop :=
  ∀ G r q, Admissible G r q → ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X]
    n d (f g : Map G r q d X) (A B : Cycle G n X), Regular f → Regular g →
    Extracts f A → Extracts g B → ∀ H, Hom f g H →
    ∃ K, Hom f g K ∧ H.HomotopicRel K {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞} ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : I, ∀ x,
        (t.val < ε → K (t,x) = f.f x) ∧ (1-ε < t.val → K (t,x) = g.f x)) ∧
      (∃ ρ : C(I,I), ρ 0 = 0 ∧ ρ 1 = 1 ∧ ∀ t x, Keeps (H (ρ t,x)) (K (t,x))) ∧
      StructuredZeroCoreSpec.RegularSlab K

end IndexGeometry.TOP05.StructuredPerturbationSpec
