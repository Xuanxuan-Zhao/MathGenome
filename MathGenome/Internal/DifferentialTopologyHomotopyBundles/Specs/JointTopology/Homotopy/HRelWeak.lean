import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HWeakLaws

noncomputable section
universe u v
namespace JointTopology.Homotopy.HRelWeak.Spec
open HRel.Spec HPi.Spec

def restriction {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (k : C(X,Y)) (h : Set.MapsTo k A B) : C(A,B) :=
  ⟨fun a => ⟨k a, h a.property⟩, (k.continuous.comp continuous_subtype_val).subtype_mk _⟩

def comparison : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (k : C(X,Y)) (h : Set.MapsTo k A B),
    weakEquivalence k → weakEquivalence (restriction k h) →
    ∀ (x : A) (y : B) (e : k x = y.val) (n : ℕ),
      Function.Bijective (HRel.Spec.induced n k h e (x := x) (y := y))

def vanishing : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (A : Set X),
    weakEquivalence (⟨Subtype.val, continuous_subtype_val⟩ : C(A,X)) ↔
    (∀ z : X, ∃ a : A, Joined z a.val) ∧
    ∀ (n : ℕ) (a : A), Subsingleton (relativePi n A a)

end JointTopology.Homotopy.HRelWeak.Spec
