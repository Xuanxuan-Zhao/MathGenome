import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1

namespace JointTopology.Whitney
open SmoothManifolds SmoothManifolds.ModelData
universe u

/-- TOP02-8.2. These local tests make sense for any two strata. -/
def coordinateIndependenceType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M}, IsBoundaryless S →
    ∀ (A B : Stratum S) (a : A.carrier)
      (c d : ModelChart n k M), c ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
      a.val ∈ c.source → a.val ∈ d.source →
      (ConditionA c A B a ↔ ConditionA d A B a) ∧
      (ConditionB c A B a ↔ ConditionB d A B a)

def secantTestType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M}, IsBoundaryless S →
    ∀ (A B : Stratum S) (a : A.carrier)
      (c : ModelChart n k M), c ∈ S.smoothStructure.val → a.val ∈ c.source →
      ConditionB c A B a → ConditionA c A B a

end JointTopology.Whitney
