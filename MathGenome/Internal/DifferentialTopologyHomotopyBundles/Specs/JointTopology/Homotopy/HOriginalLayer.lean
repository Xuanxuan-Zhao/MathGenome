import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTransport

noncomputable section
set_option maxHeartbeats 1000000
open P202Specs.SpheresDisks
open CategoryTheory P202Specs.RelativeSingularChains P202.Cellular
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.HOriginalLayer
open HCG HReplacements.Spec HLayer
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]

structure Return (s : C(E,B)) where
  r : C(mappingPath s,E)
  over : ∀ z, s (r z) = pathProj s z
  left : C(E × I,E)
  left0 : ∀ e, left (e,0) = e
  left1 : ∀ e, left (e,1) = r (constantPath s e)
  leftOver : ∀ e t, s (left (e,t)) = s e
  right : C(mappingPath s × I,mappingPath s)
  right0 : ∀ z, right (z,0) = z
  right1 : ∀ z, right (z,1) = constantPath s (r z)
  rightOver : ∀ z t, pathProj s (right (z,t)) = pathProj s z

variable [CWStructure B] (s : C(E,B)) (p : ℕ)

def stage : Pair.{u} :=
  ⟨TopCat.of {x : E // s x ∈ skeletonLT B (p+1)}, {x | s x.val ∈ skeletonLT B p}⟩

def pull (a : Cell B p) : Pair.{u} :=
  ⟨TopCat.of (K {x : E × ↥(Disk p) //
    s x.1 = characteristic B p a x.2}), {x | ‖(forgetK x).val.2.val‖ = 1}⟩

def Projects (a : Cell B p) (f : pull s p a ⟶ stage s p) : Prop :=
  ∀ x, (f.map x).val = (forgetK x).val.1

namespace Spec

def replacement : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [HCG.Spec.Generated E] [HCG.Spec.Generated B] (s : C(E,B)),
    C1_5.Spec.IsHurewiczFibration.{u,u,u} s → Continuous (constantPath s) ∧ Nonempty (Return s)

/-- Pullback on chain homotopy classes into every complex, in particular
coefficients concentrated in any degree (relative singular cohomology). -/
def comparison : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [HCG.Spec.Generated E] [HCG.Spec.Generated B] [CWStructure B] (s : C(E,B)),
    C1_5.Spec.IsHurewiczFibration.{u,u,u} s → ∀ p,
    ∃ f : ∀ a, pull s p a ⟶ stage s p, (∀ a, Projects s p a (f a)) ∧
    ∀ D : Cplx.{u},
      (∀ g : ∀ a, relC (pull s p a) ⟶ D, ∃ h : relC (stage s p) ⟶ D,
        ∀ a, Nonempty (Homotopy (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (f a) ≫ h) (g a))) ∧
      ∀ h k : relC (stage s p) ⟶ D,
        (∀ a, Nonempty (Homotopy (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (f a) ≫ h)
          (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (f a) ≫ k))) →
        Nonempty (Homotopy h k)
end Spec
end JointTopology.Homotopy.HOriginalLayer
