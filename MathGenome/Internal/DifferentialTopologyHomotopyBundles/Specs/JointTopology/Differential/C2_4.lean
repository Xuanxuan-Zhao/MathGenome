import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDegreeFiber

noncomputable section
open CategoryTheory P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains
namespace JointTopology.ModTwoDegree
variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def HasDegree (A : P202Specs.LocalOrientation.Manifold n X)
    (B : P202Specs.LocalOrientation.Manifold n Y) (f : C(X,Y)) (d : ZMod 2) : Prop :=
  ∀ (o : Orientation (ZMod 2) A) (p : Orientation (ZMod 2) B)
    (a : homology (ZMod 2) (ZMod 2) (TopCat.of X) n)
    (b : homology (ZMod 2) (ZMod 2) (TopCat.of Y) n),
    HasLocalValues (ZMod 2) o.val Set.univ (absoluteToSupported (ZMod 2) X n a) →
    HasLocalValues (ZMod 2) p.val Set.univ (absoluteToSupported (ZMod 2) Y n b) →
    OrientationSpec.Degree (ZMod 2) n f a b d

def theoremType : Prop :=
  ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (A : P202Specs.LocalOrientation.Manifold n X) (B : P202Specs.LocalOrientation.Manifold n Y)
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace Y] (f : C(X,Y)),
    (∃! d, HasDegree A B f d) ∧
    ∀ d, HasDegree A B f d →
      (∀ y, DegreeFiber.Regular n f y →
        (f ⁻¹' {y}).Finite ∧ d = (Nat.card (f ⁻¹' {y}) : ZMod 2)) ∧
      (∀ g : C(X,Y), ContinuousMap.Homotopic f g → HasDegree A B g d) ∧
      (∀ (Z : Type) [TopologicalSpace Z] (C' : P202Specs.LocalOrientation.Manifold n Z)
        [CompactSpace Z] [ConnectedSpace Z] (g : C(Y,Z)) (e : ZMod 2),
        HasDegree B C' g e → HasDegree A C' (g.comp f) (d * e)) ∧
      ∀ (o : Orientation ℤ A) (p : Orientation ℤ B)
        (a : homology ℤ ℤ (TopCat.of X) n) (b : homology ℤ ℤ (TopCat.of Y) n),
        HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ X n a) →
        HasLocalValues ℤ p.val Set.univ (absoluteToSupported ℤ Y n b) →
        ∀ k : ℤ, OrientationSpec.Degree ℤ n f a b k → d = (k : ZMod 2)

end JointTopology.ModTwoDegree
