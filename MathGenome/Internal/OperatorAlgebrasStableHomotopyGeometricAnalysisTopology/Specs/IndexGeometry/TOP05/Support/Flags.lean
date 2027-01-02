import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW

open CategoryTheory JointTopology JointTopology.Bundles.Frames
open ProjectiveFormula FlagSplitting P202Specs.CupProduct P202.Cellular
namespace IndexGeometry.TOP05.FlagsSpec
universe w

/-- Powers of the Euler class of the dual tautological line, with its
complex orientation, and powers of its change of coefficients. -/
def projectiveBasis : Prop :=
  Nonempty (NaturalCohomologyRing.{0,w} ℤ) ∧
  Nonempty (NaturalCohomologyRing.{0,w} ℚ) ∧
  ∀ (X : Type w) [TopologicalSpace X] (V : VBundle ℂ X),
    ∃ π : P V ⟶ TopCat.of X, Projection V π ∧
    ∃ (c : H ℤ (P V) 2) (q : H ℚ (P V) 2),
      Euler V (fun z => (z 0 : ℂ) + Complex.I * z 1) c ∧
      (∀ f, Rep c f → Rep q (fun s => (f s : ℚ))) ∧
      (∀ μ : NaturalCohomologyRing.{0,w} ℤ, BasisLaw V π μ c) ∧
      (∀ μ : NaturalCohomologyRing.{0,w} ℚ, BasisLaw V π μ q)

/-- Orthogonal internal sum of line subbundles on the full flag space. -/
def splits {X : Type w} [TopologicalSpace X] (V : VBundle ℂ X) : Prop :=
  ∃ p : C(Flag V,X), (∀ a, p a = a.base) ∧ Injects ℤ p ∧ Injects ℚ p ∧
    Nonempty V.Metric ∧ ∀ m : V.Metric, Split m p

def completeFlags : Prop :=
  (∀ (X : Type w) [TopologicalSpace X] [CWStructure X] (V : VBundle ℂ X), splits V) ∧
  (∀ (X : Type w) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (V : VBundle ℂ X), splits V)

end IndexGeometry.TOP05.FlagsSpec
