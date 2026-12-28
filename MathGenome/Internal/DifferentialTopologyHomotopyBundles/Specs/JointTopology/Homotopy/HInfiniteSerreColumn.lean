import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerre

open P202.Cellular
universe u v
namespace JointTopology.Homotopy.HInfiniteSerre

def columnType : Prop :=
  ∀ (M : Type v) [AddCommGroup M] (r : HSerreH.Rules.{u,v})
    (D : ∀ X : Fibration.{u}, Sequence M X r),
    (∀ {X Y} (g : Square X Y), ∃ f : PageMap (D X).pages (D Y).pages,
      Natural (D X) (D Y) g f) →
    (∀ X, Stable (D X).pages) →
    ∀ X, (∀ b : X.B, PathConnectedSpace (HFiberWeak.Spec.Fiber X.s b)) →
      ∀ (n : ℕ) (b : X.B), b ∈ skeletonLT X.B 1 → Column (D X) b n

end JointTopology.Homotopy.HInfiniteSerre
