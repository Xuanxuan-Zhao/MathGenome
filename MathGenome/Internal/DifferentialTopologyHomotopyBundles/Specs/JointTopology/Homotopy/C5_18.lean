import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalUnion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRatCriterion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_17

noncomputable section
universe u v
open scoped TensorProduct
namespace JointTopology.Homotopy.C5_18.Spec
open P202.Cellular HPi.Spec PL

/-- Degree r+2 of any minimal model. Only finiteness of rational homotopy
is needed for the construction, and comparison works in arbitrary universes. -/
def generators : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {X : Type u} [TopologicalSpace X] [CWStructure X] [SimplyConnectedSpace X]
    (x : ↥(skeleton X 0)),
    (∀ r : ℕ, FiniteDimensional ℚ (ℚ ⊗[ℤ] additivePi (r+1) X x.val)) →
    ∀ M : Model.{v,u} (space P (TopCat.of X)), ∀ r : ℕ,
      Nonempty (M.minimal.V (r+2) ≃ₗ[ℚ] ((ℚ ⊗[ℤ] additivePi (r+1) X x.val) →ₗ[ℚ] ℚ))

/-- Includes existence of the induced map and the equivalence test for
every representative, for arbitrary simply connected based CW spaces. -/
def maps : Prop := HRatCriterion.Spec.criterion.{u}

end JointTopology.Homotopy.C5_18.Spec
