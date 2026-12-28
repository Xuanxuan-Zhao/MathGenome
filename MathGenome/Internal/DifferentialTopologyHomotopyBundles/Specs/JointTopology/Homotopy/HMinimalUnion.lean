import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_9

noncomputable section
universe u
open scoped TensorProduct
namespace JointTopology.Homotopy.HMinimalUnion.Spec
open P202.Cellular HPi.Spec PL HUniversalPrimitive.Spec

/-- The model constructed by union in the proof of 5.18. Only the
homotopy finiteness is needed. We put the scalar factor first to use
the canonical rational module structure. -/
def existence : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {X : Type u} [TopologicalSpace X] [CWStructure X] [SimplyConnectedSpace X]
    (x : ↥(skeleton X 0)),
    (∀ r : ℕ, FiniteDimensional ℚ (ℚ ⊗[ℤ] additivePi (r+1) X x.val)) →
    ∃ L : PL.Model.{u,u} (Alg P X), ∀ r : ℕ,
      Nonempty (L.minimal.V (r+2) ≃ₗ[ℚ] ((ℚ ⊗[ℤ] additivePi (r+1) X x.val) →ₗ[ℚ] ℚ))

end JointTopology.Homotopy.HMinimalUnion.Spec
