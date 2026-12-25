import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin
import Mathlib.Topology.Constructions

namespace Specs.JointGeometry.GEO13_Projections

open Set GEO13_OMin

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

local instance : TopologicalSpace F := Preorder.topology F

/-- Closed definable relations bounded in the second coordinate group have closed first projection. -/
def closedProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {r : Set (Fin m ⊕ Fin n → F)},
      Definable E r → IsClosed r →
      (∃ B : F, ∀ z ∈ r, ∀ j : Fin n, |z (.inr j)| ≤ B) →
      IsClosed {x : Fin m → F | ∃ y : Fin n → F, Sum.elim x y ∈ r}

/-- A continuous definable map from a closed bounded definable set has closed bounded image. -/
def closedBoundedImageStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {s : Set (Fin m → F)} {f : s → Fin n → F},
      Definable E s → IsClosed s →
      (∃ B : F, ∀ x ∈ s, ∀ i : Fin m, |x i| ≤ B) →
      DefinableMap E f → Continuous f →
      IsClosed (range f) ∧ (∃ B : F, ∀ y ∈ range f, ∀ j : Fin n, |y j| ≤ B)

/-- A continuous definable scalar map on a nonempty closed bounded definable set
attains its minimum and maximum. -/
def extremeValueStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m : ℕ} {s : Set (Fin m → F)} {f : s → F},
      Definable E s → IsClosed s → s.Nonempty →
      (∃ B : F, ∀ x ∈ s, ∀ i : Fin m, |x i| ≤ B) →
      DefinableMap E (fun x : s => fun _ : Fin 1 => f x) → Continuous f →
      ∃ a b : s, ∀ x : s, f a ≤ f x ∧ f x ≤ f b

/-- The inverse of a continuous definable bijection onto its image is continuous. -/
def continuousInverseStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {s : Set (Fin m → F)} {f : s → Fin n → F},
      Definable E s → IsClosed s →
      (∃ B : F, ∀ x ∈ s, ∀ i : Fin m, |x i| ≤ B) →
      DefinableMap E f → Continuous f →
      ∀ h : Function.Injective f, Continuous (Equiv.ofInjective f h).symm

end Specs.JointGeometry.GEO13_Projections
