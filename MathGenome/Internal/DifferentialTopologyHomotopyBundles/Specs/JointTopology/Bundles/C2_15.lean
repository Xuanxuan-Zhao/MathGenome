import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_14

open P202Specs.CupProduct
namespace JointTopology.Characteristic
open ProjectiveFormula
universe w

def comparisonRealType : Prop := topRealType.{w}
def comparisonComplexType : Prop := topComplexType.{w}

/-- Reduction on every integral cocycle representative. -/
def comparisonEvenType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    {B : Type w} [TopologicalSpace B] (W : VBundle ℂ B) (i : ℕ),
    ∀ f, Rep (chern μ W i) f →
      Rep (n := 2*i) (Nat.one_mul (2*i) ▸ sw ν W.underlyingReal (2*i))
        (fun s => (f s : ZMod 2))

def comparisonOddType : Prop :=
  ∀ (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    {B : Type w} [TopologicalSpace B] (W : VBundle ℂ B) (i : ℕ),
      sw ν W.underlyingReal (2*i+1) = 0

/-- Any model of the conjugate bundle, identified by a continuous
fiberwise complex-antilinear isomorphism. -/
def comparisonConjugateType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ)
    {B : Type w} [TopologicalSpace B] (W U : VBundle ℂ B),
     (∃ e : W.underlyingReal.Iso U.underlyingReal, ∀ x (c : ℂ) (v : W.E x),
      e.equiv x (c • v) = (fun u : U.E x => star c • u) (e.equiv x v)) →
      ∀ i : ℕ, chern μ U i = (-1 : ℤ)^i • chern μ W i

end JointTopology.Characteristic
