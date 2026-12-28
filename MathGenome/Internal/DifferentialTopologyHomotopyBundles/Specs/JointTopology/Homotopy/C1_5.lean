import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG

namespace JointTopology.Homotopy.C1_5.Spec

open JointTopology.Homotopy.HCG
open JointTopology.Homotopy.HCG.Spec

universe u v w

/-- Evaluation coordinates for homotopies on the compactly generated cylinder. -/
private abbrev atTime {Y : Type w} [TopologicalSpace Y] (y : Y) (t : unitInterval) :
    kProd Y ↥unitInterval :=
  forgetK.symm (y, t)

def HasHomotopyLiftingPropertyType :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B],
    C(E, B) → ∀ (Y : Type w) [TopologicalSpace Y], Prop

/-- Lift the entire homotopy with a specified initial map. -/
def HasHomotopyLiftingProperty {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B))
    (Y : Type w) [TopologicalSpace Y] : Prop :=
  ∀ (h : C(kProd Y ↥unitInterval, B)) (f : C(Y, E)),
    (∀ y, p (f y) = h (atTime y 0)) →
    ∃ H : C(kProd Y ↥unitInterval, E),
      (∀ y, H (atTime y 0) = f y) ∧ ∀ y t, p (H (atTime y t)) = h (atTime y t)

def IsHurewiczFibrationType :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B], C(E, B) → Prop

def IsHurewiczFibration {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (p : C(E, B)) : Prop :=
  ∀ (Y : Type w) [TopologicalSpace Y] [Generated Y], HasHomotopyLiftingProperty p Y

def IsSerreFibrationType :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B], C(E, B) → Prop

/-- At dimension zero the function space on the empty index set is a point. -/
def IsSerreFibration {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (p : C(E, B)) : Prop :=
  ∀ m : ℕ, HasHomotopyLiftingProperty p (Fin m → ↥unitInterval)

def IsCofibrationType :=
  ∀ {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]
    [Generated A] [Generated X], C(A, X) → Prop

/-- Identify the domain with the k-subspace of the image, then require
extension with both the initial map and the prescribed homotopy fixed. -/
def IsCofibration {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]
    [Generated A] [Generated X] (i : C(A, X)) : Prop :=
  (∃ e : A ≃ₜ kSubspace (Set.range i), ∀ a, (forgetK (e a)).val = i a) ∧
  ∀ (Z : Type w) [TopologicalSpace Z] [Generated Z]
    (f : C(X, Z)) (h : C(kProd A ↥unitInterval, Z)),
    (∀ a, h (atTime a 0) = f (i a)) →
    ∃ H : C(kProd X ↥unitInterval, Z),
      (∀ x, H (atTime x 0) = f x) ∧ ∀ a t, H (atTime (i a) t) = h (atTime a t)

end JointTopology.Homotopy.C1_5.Spec
