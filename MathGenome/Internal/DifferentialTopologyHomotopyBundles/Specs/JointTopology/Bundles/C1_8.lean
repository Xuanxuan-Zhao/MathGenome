import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFibration

namespace JointTopology.Bundles.Expected
open P202Specs.Topology Specs.Geo0702.Core.Principal
attribute [local instance] JointTopology.Homotopy.HPi.Spec.componentGroup
universe u

/-- TOP06-1.8. The natural bijection is expressed on representatives:
pullback lands in numerable bundles, identifies exactly homotopic maps,
hits every isomorphism class and commutes with base change up to isomorphism. -/
def classificationAndGroups : Prop :=
  ∀ {d : ℕ} (G : Type u) [Group G] [TopologicalSpace G]
    (S : JointTopology.Manifold d .euclidean G), LieStructure S →
    ∃ U : PrincipalBundle G (BG G) (EG G),
      U.proj = EG.proj ∧ U.action = EG.action G ∧ NumerablePrincipal U ∧
      (∀ (X : Type u) [TopologicalSpace X] [T2Space X],
        (∀ f : C(X,BG G), NumerablePrincipal (pullback U f f.continuous)) ∧
        (∀ f g : C(X,BG G), f.Homotopic g ↔
          Nonempty (PrincipalIso (pullback U f f.continuous) (pullback U g g.continuous))) ∧
        (∀ {P : Type u} [TopologicalSpace P] (B : PrincipalBundle G X P),
          NumerablePrincipal B → ∃ f : C(X,BG G),
            Nonempty (PrincipalIso B (pullback U f f.continuous))) ∧
        ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] (f : C(X,BG G)) (g : C(Y,X)),
          Nonempty (PrincipalIso (pullback (pullback U f f.continuous) g g.continuous)
            (pullback U (f.comp g) (f.comp g).continuous))) ∧
      PathConnectedSpace (BG G) ∧
      (letI := U.group_topology
       ∀ b : BG G, (∀ n : ℕ, Nonempty (HigherPi (n+2) (BG G) b ≃* HigherPi (n+1) G 1)) ∧
         Nonempty (HigherPi 1 (BG G) b ≃* PathComponents G))

end JointTopology.Bundles.Expected
