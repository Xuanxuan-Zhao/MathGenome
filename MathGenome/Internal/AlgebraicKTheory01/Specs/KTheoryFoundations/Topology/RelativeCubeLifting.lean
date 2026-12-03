import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

universe u v

open P202Specs.Topology (UnitCube CubeBoundary)

namespace KTheoryFoundations.Topology.RelativeCubeLiftingSpec

/-- A relative lift up to homotopy with the whole boundary held fixed. -/
def HasLift {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Prop :=
  ∀ (n : ℕ) (u : C(↥(CubeBoundary n), A)) (v : C(UnitCube n, B)),
    (∀ x : CubeBoundary n, f (u x) = v x) →
    ∃ w : C(UnitCube n, A), (∀ x : CubeBoundary n, w x = u x) ∧
      Nonempty (v.HomotopyRel (f.comp w) (CubeBoundary n))

set_option linter.checkUnivs false in
def HasLiftType := type_of% (@HasLift)

def weakEquivalence_iff_hasRelativeCubeLifting : Prop :=
  ∀ {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)), KTheoryFoundations.TopologyModelSpec.IsWeakEquivalence f ↔ HasLift f

end KTheoryFoundations.Topology.RelativeCubeLiftingSpec
