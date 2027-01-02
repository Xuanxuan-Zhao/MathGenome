import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.UnitInterval

noncomputable section
namespace IndexGeometry.AN10.FramePath.Spec
open scoped Ring
universe u v z
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

def aux {A : Type u} [CStarAlgebra A] (p q : A) := q*p + (1-q)*(1-p)

def frame {A : Type u} [CStarAlgebra A] (p q : A) :=
  aux p q * (CFC.sqrt (star (aux p q) * aux p q))⁻¹ʳ

def LocalFrame : Prop :=
  ∀ (A : Type u) [CStarAlgebra A],
    ContinuousOn (fun x : A × A => frame x.1 x.2)
      {x | IsStarProjection x.1 ∧ IsStarProjection x.2 ∧ ‖x.1 - x.2‖ < 1} ∧
    ∀ p q : A, IsStarProjection p → IsStarProjection q → ‖p-q‖ < 1 →
      IsUnit (aux p q) ∧ frame p q ∈ unitary A ∧ frame p q * p * star (frame p q) = q ∧
      (p = q → frame p q = 1) ∧
      ∀ (B : Type v) [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B), φ (frame p q) = frame (φ p) (φ q)

def Family : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (X : Type z) [TopologicalSpace X] [CompactSpace X]
    (p : unitInterval × X → A), Continuous p → (∀ y, IsStarProjection (p y)) →
    ∃ w : unitInterval × X → A, Continuous w ∧ ∀ x,
      w (0,x) = 1 ∧ (∀ t, w (t,x) ∈ unitary A ∧ w (t,x) * p (0,x) * star (w (t,x)) = p (t,x)) ∧
      ∀ (B : Type v) [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B),
        (∀ t, φ (p (t,x)) = φ (p (0,x))) → ∀ t, φ (w (t,x)) = 1

def Single : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (p : unitInterval → A),
    Continuous p → (∀ t, IsStarProjection (p t)) →
    ∃ w : unitInterval → A, Continuous w ∧ w 0 = 1 ∧
      (∀ t, w t ∈ unitary A ∧ w t * p 0 * star (w t) = p t) ∧
      ∀ (B : Type v) [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B),
        (∀ t, φ (p t) = φ (p 0)) → ∀ t, φ (w t) = 1

end IndexGeometry.AN10.FramePath.Spec
