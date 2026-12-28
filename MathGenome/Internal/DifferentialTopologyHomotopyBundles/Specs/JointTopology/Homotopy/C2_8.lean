import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRelWeak

noncomputable section
universe u
open P202Specs.Topology P202Specs.RelativeFundamentalClass
namespace JointTopology.Homotopy.C2_8.Spec
open HDiskClass.Spec HPi.Spec HRel.Spec

/-- Degree n+2. The marked point witnesses nonemptiness. -/
def relative (h : Family.{u}) : Prop :=
  ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [HCG.Spec.Generated X]
    (A : Set X) (x : A), (∀ a b : A, Joined a b) →
    (∀ a : A, Subsingleton (positivePi 0 A a)) → relativeConnected (n+1) A →
    Function.Bijective (h n X A x) ∧
      ∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (boundaryPair X A))

/-- Reduced singular homology of a pointed space is taken relative to its point. -/
def absolute (f : Absolute.{u}) : Prop :=
  ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [HCG.Spec.Generated X] (x : X),
    (∀ y : X, Joined y x) →
    (∀ r : ℕ, r+1 ≤ n+1 → ∀ y : X, Subsingleton (positivePi r X y)) →
    Function.Bijective (f n X x) ∧
      ∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (boundaryPair X {x}))

def basedNatural (f : Absolute.{u}) : Prop :=
  ∀ (n : ℕ) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (k : PointedMap X Y x y) (a : HigherPi (n+2) X x),
    f n Y y (higherInduced (n+1) k a) =
      (H (n+2)).map (TopCat.ofHom k.map) (f n X x a)

def hurewicz : Prop :=
  ∃ (z : ∀ n, Volume.{u} (n+1)) (h : Family.{u}) (f : Absolute.{u}),
    (∀ n, ∃ e : Volume.{u} (n+1) ≃ₗ[ℤ] ℤ, e (z n) = 1) ∧
    formula z h ∧ natural h ∧ additive h ∧ compatible h ∧ specializes h f ∧
    sphereFormula f ∧ relative h ∧ absolute f ∧ basedNatural f

end JointTopology.Homotopy.C2_8.Spec
