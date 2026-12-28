import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_2

noncomputable section
open CategoryTheory
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open JointTopology.DiskSpec JointTopology.ChartSignSpec JointTopology.LocalDegree
namespace JointTopology.DegreeFiber
universe u
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Equidimensional regularity in centered coordinates. Only C¹ germs at
the preimages are required. -/
def Regular (n : ℕ) (f : C(X,Y)) (y : Y) : Prop :=
  ∀ x : f ⁻¹' {y}, ∃ (p : Chart n x.val) (q : Chart n y) (A : E n ≃L[ℝ] E n),
    Germ (fun z => q.e.symm (f (p.e z))) A

/-- Compute the local coefficient by excising to any isolating chart
patch, lifting the source generator and pushing it to the target pair. -/
def Coefficient (R : Type u) [CommRing R] {n : ℕ} (f : C(X,Y)) (y : Y)
    (x : f ⁻¹' {y}) (a : LocalGroup R X x.val n) (b : LocalGroup R Y y n) (c : R) : Prop :=
  let F := relativeHomologyFunctor R R (n : ℤ)
  ∃ (p : Chart n x.val) (B : Patch (E n)) (h : B.carrier ⊆ p.e.source)
    (k : B.cut.excised ⟶ localPair Y y), (∀ z, k.map z = f (p.e z.val)) ∧
    ∃ z, F.map (p.param B h) z = a ∧ F.map k z = c • b

def formulaType : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (A : P202Specs.LocalOrientation.Manifold n X) (B : P202Specs.LocalOrientation.Manifold n Y)
    (o : P202Specs.LocalOrientation.Orientation R A) (p : P202Specs.LocalOrientation.Orientation R B)
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace Y] (f : C(X,Y)) (y : Y),
    Regular n f y →
    (f ⁻¹' {y}).Finite ∧
    (∃! c : (f ⁻¹' {y}) → R, ∀ x, Coefficient R f y x (o.val x.val) (p.val y) (c x)) ∧
    ∀ [Fintype (f ⁻¹' {y})] (c : (f ⁻¹' {y}) → R),
      (∀ x, Coefficient R f y x (o.val x.val) (p.val y) (c x)) →
      ∀ (a : homology R R (TopCat.of X) n) (b : homology R R (TopCat.of Y) n),
        HasLocalValues R o.val Set.univ (absoluteToSupported R X n a) →
        HasLocalValues R p.val Set.univ (absoluteToSupported R Y n b) →
        ∀ d : R, OrientationSpec.Degree R n f a b d ↔ d = ∑ x, c x
end JointTopology.DegreeFiber
