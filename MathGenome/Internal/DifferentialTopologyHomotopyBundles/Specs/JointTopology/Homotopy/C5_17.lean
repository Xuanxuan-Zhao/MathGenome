import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalRigid

namespace JointTopology.Homotopy.PL
universe u v w

/-- The unit identifies ℚ with H⁰, and H¹ vanishes. -/
def ConnectedCohomology (A : CDGA) : Prop :=
  (∀ a ∈ A.grade 0, A.d a = 0 → ∃! r : ℚ, Step.Exact A (a - algebraMap ℚ A r)) ∧
  (∀ a ∈ A.grade 1, A.d a = 0 → Step.Exact A a)

def minimalModelSpec : Prop :=
  ∀ A : CDGA.{w}, ConnectedCohomology A →
    (∀ i, FiniteDimensional ℚ (A.cohomologyGrade i)) →
    Nonempty (Model.{u,w} A) ∧
    (∀ M : Model.{u,w} A, ∀ i, FiniteDimensional ℚ (M.minimal.V i)) ∧
    ∀ (M : Model.{u,w} A) (N : Model.{v,w} A),
      ∃ (f : CDGA.Hom M.source N.source) (g : CDGA.Hom N.source M.source),
        Function.LeftInverse g.toAlgHom f.toAlgHom ∧ Function.RightInverse g.toAlgHom f.toAlgHom

end JointTopology.Homotopy.PL
