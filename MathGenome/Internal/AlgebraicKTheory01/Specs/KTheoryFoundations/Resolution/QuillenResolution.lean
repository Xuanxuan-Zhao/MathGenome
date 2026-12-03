import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.AdmissibleResolutionLength
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.ShortResolutionComparison

/-! Quillen's resolution theorem on small exact models. -/

open CategoryTheory CategoryTheory.Limits

namespace KTheoryFoundations.Specs.D02

universe u

open D02Short (InImage ReflectsConflations)
open Resolution (IsClosedUnderConflationExtensions IsClosedUnderDeflationKernels)

/-- The given full inclusion with inherited conflations induces a homotopy equivalence on the canonical Q-based K-spaces
and an isomorphism in each nonnegative degree.
The middle terms and final cycle of each finite admissible resolution lie in the
essential image of the inclusion. -/
def QuillenResolution : Prop :=
  ∀ {P H : Type u} [SmallCategory P] [Preadditive P] [HasFiniteBiproducts P]
    [SmallCategory H] [Preadditive H] [HasFiniteBiproducts H]
    {A : ExactStructureData P} {B : ExactStructureData H} {F : P ⥤ H}
    [F.Full] [F.Faithful] (hF : C01.isExactFunctorValue A B F),
    ReflectsConflations hF →
    IsClosedUnderConflationExtensions B (InImage F) →
    IsClosedUnderDeflationKernels B (InImage F) →
    (∀ M : H, D02Def.hasFiniteAdmissibleResolutionValue B (InImage F) M) →
    ∃ maps : C04.ExactMaps hF,
      TopologyModelSpec.IsWeakEquivalence maps.bq.map ∧
      P202Specs.Topology.HasHomotopyInverse maps.bq.map ∧
      TopologyModelSpec.IsWeakEquivalence maps.space.map ∧
      P202Specs.Topology.HasHomotopyInverse maps.space.map ∧
      ∀ n, Function.Bijective (maps.group n)

end KTheoryFoundations.Specs.D02
