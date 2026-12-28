import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerre
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBChange
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open CategoryTheory P202Specs.SingularChains
universe u v
namespace JointTopology.Homotopy.HWeakStage.Spec
open HInfiniteSerre HFiberWeak.Spec

def equivalence (B : Type v) [CommRing B] {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n : ℤ, IsIso ((homologyFunctor B B n).map f)

/-- The comparison at a Postnikov stage, with one ordinary fiber over a
chosen point. No dimension bound on either CW base is needed. -/
def comparison : Prop :=
  ∀ (B : Type v) [CommRing B] {X Y : Fibration.{u}} (g : Square X Y),
    SimplyConnectedSpace X.B → SimplyConnectedSpace Y.B →
    equivalence B (TopCat.ofHom g.b) →
    ∀ (x : X.B) (G : C(Fiber X.s x, Fiber Y.s (g.b x))),
      (∀ z, (HCG.forgetK (G z)).val = g.e (HCG.forgetK z).val) →
      equivalence B (TopCat.ofHom G) → equivalence B (TopCat.ofHom g.e)

end JointTopology.Homotopy.HWeakStage.Spec
