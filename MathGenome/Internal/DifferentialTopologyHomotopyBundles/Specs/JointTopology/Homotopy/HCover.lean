import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringClassification
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section
universe u v w
namespace JointTopology.Homotopy.HCover.Spec
open P202Specs.Topology SubgroupCover

abbrev pathLiftingType := CoveringExpected.pathLifting.{u,v}
abbrev homotopyLiftingType := CoveringExpected.homotopyLifting.{u,v,w}
abbrev universalCoverType := ClassificationExpected.universalCover.{u,v}

abbrev Total {B : Type u} [TopologicalSpace B] (b : B) :=
  SubgroupCover b (⊥ : Subgroup (Pi1 B b))

abbrev groupRingType := ∀ {B : Type u} [TopologicalSpace B], B → Type u
abbrev groupRing {B : Type u} [TopologicalSpace B] (b : B) :=
  MonoidAlgebra ℤ (Pi1 B b)

def identificationType : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] (b : B),
    Function.Bijective (fun a : Σ z : B, PathClass b z => mkClass ⊥ a.2)

abbrev prependType := ∀ {B : Type u} [TopologicalSpace B] {b : B},
  Pi1 B b → Total b → Total b

/-- The computation law below makes the choice of representative immaterial. -/
def prepend {B : Type u} [TopologicalSpace B] {b : B}
    (g : Pi1 B b) (q : Total b) : Total b :=
  mkClass ⊥ ((pathClass g).trans q.2.out)

def prependClassType : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] {b z : B} (g : Pi1 B b) (a : PathClass b z),
    prepend g (mkClass ⊥ a) = mkClass ⊥ ((pathClass g).trans a)

def actionType : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] {b : B},
    (∀ q : Total b, prepend 1 q = q) ∧
    (∀ (g h : Pi1 B b) (q : Total b), prepend (g * h) q = prepend g (prepend h q)) ∧
    (∀ (g : Pi1 B b) (q : Total b), endpoint ⊥ (prepend g q) = endpoint ⊥ q) ∧
    (∀ g : Pi1 B b, Continuous (prepend g))

def simplyTransitiveType : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] {b : B} (q r : Total b),
    endpoint ⊥ q = endpoint ⊥ r → ∃! g : Pi1 B b, prepend g q = r

end JointTopology.Homotopy.HCover.Spec
