import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData

namespace JointTopology.Homotopy.C5_16.Spec
open HPi.Spec HLocalData.Spec C1_1.Spec

/-- The fundamental group itself vanishes. For the abelian groups in degrees
j+2 we use extension of scalars along ℤ → ℚ. -/
def sphereHomotopy : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ x : Sphere n,
    Subsingleton (positivePi 0 (Sphere n) x) ∧
    ∀ j : ℕ, let G := scalarExtension ℚ (additivePi (j+1) (Sphere n) x)
             (j+2 = n ∨ Even n ∧ j+2 = 2*n-1 → Nonempty (G ≃+ ℚ)) ∧
             (j+2 ≠ n → (Even n → j+2 ≠ 2*n-1) → Subsingleton G)

end JointTopology.Homotopy.C5_16.Spec
