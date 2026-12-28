import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEuler

noncomputable section
open CategoryTheory P202Specs.CupProduct P202Specs.LocalOrientation
open Top03Specs.LocalSingular (vertex)
namespace JointTopology.Characteristic
open ProjectiveFormula EulerSpec BOrientationSpec LocalSystems
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [-instance] AddCommGroup.toIntModule
universe w
variable {X : Type w} [TopologicalSpace X]

def complexDualType : Prop :=
  ∀ {B : Type w} [TopologicalSpace B] (V : VBundle ℂ B), V.rank = 1 →
    V.Metric → ∀ (h : V.underlyingReal.rank = 2 * V.rank)
    (r : V.underlyingReal.rank = 2) (hr : 0 < V.underlyingReal.rank)
    (O : Orientation V.underlyingReal)
    (φ : O.system ⟶ constant (TopCat.of B) (ModuleCat.of ℤ ℤ)),
    (∀ x b, ComplexFrame V h x b → ∀ a, LinearSignSpec.Oriented ℤ b 1 a →
      φ.app ⟨x⟩ (O.fiber x a) = (1 : ℤ)) →
    ∀ v : H ℤ (TopCat.of B) 2, ReadsTop V.underlyingReal r hr O φ v →
    ∀ u : H ℤ (P V) 2, Euler V (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) u →
    ∀ π : P V ⟶ TopCat.of B, Projection V π → hPullback ℤ π 2 v = -u
end JointTopology.Characteristic
