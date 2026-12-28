import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMonoCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPull

noncomputable section
universe u
namespace JointTopology.Homotopy.C3_3
open P202.Cellular P202Specs.Topology Bar HMonoCover.Spec
open Specs.Geo0702.Core.Principal Bundles

variable {X Y G : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] [TopologicalSpace G] {x : X} {y : Y}

def markedPull (D : Marked G y) (f : PointedMap X Y x y) : Marked G x where
  total := PullbackTotal D.bundle f.map
  bundle := pullback D.bundle f.map f.map.continuous
  mark := ⟨(x,D.mark),f.point.trans D.point.symm⟩
  point := rfl

def universal (B : PrincipalBundle G (BG G) (EG G)) (p : B.proj = ⇑(barMap G)) :
    Marked G (vertex G) where
  total := EG G
  bundle := B
  mark := identityVertex G
  point := congrFun p _

def Iso {E D : Type u} [TopologicalSpace E] [TopologicalSpace D]
    (A : PrincipalBundle G X E) (B : PrincipalBundle G X D) :=
  Nonempty (PrincipalIso A B)

/-- Each pair of surjectivity and equivalence of relations presents a bijection
on classes. Forgetting the mark leaves exactly the displayed ordinary pullback. -/
def Spec.classification : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G],
  ∃ (B : PrincipalBundle G (BG G) (EG G)) (p : B.proj = ⇑(barMap G))
    (e : Pi1 (BG G) (vertex G) ≃* G),
    B.action = action G ∧ Represents (universal B p) e.toMonoidHom ∧
    ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
      (x : X), x ∈ skeleton X 0 →
    let M := fun f : PointedMap X (BG G) x (vertex G) => markedPull (universal B p) f
    let U := fun f : C(X,BG G) => pullback B f f.continuous
    (∀ f, Represents (M f) (e.toMonoidHom.comp f.induced)) ∧
    (∀ D : Marked G x, ∃ f, Same (M f) D) ∧
    (∀ f g, Same (M f) (M g) ↔ Nonempty (f.BasedHomotopy g)) ∧
    (∀ D : PrincipalObject G X, ∃ f, Iso (U f) D.bundle) ∧
    (∀ f g, Iso (U f) (U g) ↔ f.Homotopic g) ∧
    (∀ f g, Iso (M f).bundle (M g).bundle ↔
      ∃ h : G, ∀ a, e (g.induced a) = h⁻¹ * e (f.induced a) * h) ∧
    (∀ (Y : Type u) [TopologicalSpace Y] (y : Y) (k : PointedMap Y X y x) (f),
      Same (markedPull (M f) k) (markedPull (universal B p) (f.comp k))) ∧
    (∀ (Y : Type u) [TopologicalSpace Y] (k : C(Y,X)) (f : C(X,BG G)),
      Iso (pullback (U f) k k.continuous) (pullback B (f.comp k) (f.comp k).continuous))

end JointTopology.Homotopy.C3_3
