import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Bockstein

noncomputable section
namespace JointTopology.BBockstein
open Geo0702.Bockstein.Spec Opposite
universe w

/-- Ordinary singular cohomology in the shared chain model. -/
abbrev HOrd (R : Type) [CommRing R] (X : TopCat.{w}) (q : ℤ) :=
  (Chains.ordinaryCohomologyFunctor_value R R q).obj (op X)

/-- Exactness at the second integral group and at the mod-two group.
The maps are fixed by simplex reduction and the half-coboundary graph. -/
def exactness_type : Prop :=
  ∀ X : TopCat.{w},
    (∀ a : HOrd ℤ X 2, rho₂ X a = 0 ↔ ∃ b : HOrd ℤ X 2, (2 : ℤ) • b = a) ∧
    (∀ z : HOrd Chains.F₂ X 2, beta X z = (0 : HOrd ℤ X 3) ↔
      ∃ a : HOrd ℤ X 2, rho₂ X a = z)

/-- The cochain short exact sequence, identification of reduction,
and connecting homomorphism on all lifts. -/
def coefficients_type : Prop :=
  coefficientExactness_type.{w} ∧ reductionMatching_type.{w} ∧
  formula_type.{w} ∧ additivity_type.{w}

end JointTopology.BBockstein
