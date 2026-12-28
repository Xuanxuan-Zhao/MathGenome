import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPairLow

noncomputable section
universe u v
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_4.Spec
open HRel.Spec C1_2.Spec

def incl {X : Type u} [TopologicalSpace X] {A : Set X} (x : A) :
    PointedMap A X x x.val := ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩

def exactGroups : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : A) (n : ℕ),
    (∀ a, a ∈ Set.range (boundary (x := x) n) ↔ higherInduced n (incl x) a = 1) ∧
    (∀ j : HigherPi (n+1) X x.val → relativePi n A x, includes j →
      ∀ a, a ∈ Set.range (higherInduced n (incl x)) ↔ j a = constantClass n A x) ∧
    (∀ j : HigherPi (n+2) X x.val → relativePi (n+1) A x, includes j →
      ∀ a, a ∈ Set.range j ↔ boundary n a = 1)

def naturalIncl : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (x : A) (y : B) (k : PointedMap X Y x.val y.val)
    (r : PointedMap A B x y), (∀ a, (r.map a).val = k.map a) →
    (∀ n a, higherInduced n k (higherInduced n (incl x) a) =
      higherInduced n (incl y) (higherInduced n r a)) ∧
    ∀ a, componentMap k.map (componentMap (incl x).map a) =
      componentMap (incl y).map (componentMap r.map a)

def pairSequence : Prop :=
  C1_2.Spec.groups.{u} ∧ C1_2.Spec.inclusion.{u} ∧ exactGroups.{u} ∧
  HPairLow.Spec.tail.{u} ∧ C1_2.Spec.naturality.{u,v} ∧ naturalIncl.{u,v}

end JointTopology.Homotopy.C1_4.Spec
