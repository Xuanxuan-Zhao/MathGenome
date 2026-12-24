import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JordanSides
import Mathlib.Analysis.Analytic.Order

noncomputable section

open Set
open scoped unitInterval BigOperators

namespace Specs.YeChenExp.Jordan

open _root_.D12Complex (HolomorphicOn BiholomorphicPair IsDomain)
open JordanSides (RegularJordanLoop IsJordanSides ParameterCircle lift)
open Winding (ComplexCurve winding)

/-- The geometric sides of a Jordan trace, for a continuous circle parametrization. -/
structure JordanBoundarySides (K D E : Set ℂ) : Prop where
  open_inside : IsOpen D
  open_outside : IsOpen E
  connected_inside : IsConnected D
  connected_outside : IsConnected E
  bounded_inside : Bornology.IsBounded D
  unbounded_outside : ¬ Bornology.IsBounded E
  disjoint : Disjoint D E
  union_eq : D ∪ E = Kᶜ
  frontier_inside : frontier D = K
  frontier_outside : frontier E = K

def circleTraversal (c : C(ParameterCircle, ℂ)) : ComplexCurve :=
  ⟨fun t => lift c t, c.continuous.comp
    (AddCircle.continuous_mk' _ |>.comp continuous_subtype_val)⟩

/-- Only one regular point is needed. In particular the pieces of a regular
piecewise C¹ Jordan loop need no higher smoothness. -/
def HasRegularPoint (c : C(ParameterCircle, ℂ)) : Prop :=
  ∃ t : ℝ, DifferentiableAt ℝ (lift c) t ∧ deriv (lift c) t ≠ 0

/-- The order is the analytic order of the function after subtracting the target. -/
def PreimageCount (D : Set ℂ) (f : ℂ → ℂ) (w : ℂ) (n : ℕ) : Prop :=
  ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ D ∧ f z = w) ∧
    (∀ z ∈ S, 0 < analyticOrderNatAt (fun p => f p - w) z) ∧
    n = ∑ z ∈ S, analyticOrderNatAt (fun p => f p - w) z

/-- Traverse the image in the same order as the given boundary. -/
def imageTraversal (γ : ComplexCurve) (f : ℂ → ℂ) (hf : ContinuousOn f (range γ)) :
    ComplexCurve :=
  ⟨f ∘ γ, hf.comp_continuous γ.continuous (fun t => mem_range_self t)⟩

/-- The signed count for an oriented boundary, stated using its interior and exterior
indices. This formulation permits continuous traversals, including piecewise C¹ ones. -/
def boundaryArgumentPrinciple_type : Prop :=
  ∀ (γ : ComplexCurve) (D Ω : Set ℂ) (f : ℂ → ℂ) (k : ℤ) (w : ℂ),
    γ 1 = γ 0 → IsOpen D → Bornology.IsBounded D → frontier D = range γ →
    closure D ⊆ Ω → HolomorphicOn Ω f →
    (k = 1 ∨ k = -1) →
    (∀ a ∈ D, winding γ a = k) →
    (∀ a ∉ closure D, winding γ a = 0) →
    (∀ a ∈ range γ, f a ≠ w) →
    ∃ n : ℕ, PreimageCount D f w n ∧
      ∀ hf : ContinuousOn f (range γ), winding (imageTraversal γ f hf) w = k * (n : ℤ)

def jordanArgumentPrinciple_type : Prop :=
  ∀ (c : RegularJordanLoop) (D E Ω : Set ℂ) (f : ℂ → ℂ) (w : ℂ),
    IsJordanSides c D E → closure D ⊆ Ω → HolomorphicOn Ω f →
    (∀ z ∈ c.trace, f z ≠ w) →
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ (∀ z ∈ D, winding c.traversal z = k) ∧
    ∃ n : ℕ, PreimageCount D f w n ∧
      ∀ hf : ContinuousOn f (range c.traversal),
        winding (imageTraversal c.traversal f hf) w = k * (n : ℤ)

def jordanImage_type : Prop :=
  ∀ (c d : RegularJordanLoop) (D E A B Ω : Set ℂ) (f : ℂ → ℂ),
    IsJordanSides c D E → IsJordanSides d A B → closure D ⊆ Ω → HolomorphicOn Ω f →
    (∀ t, d.curve t = f (c.curve t)) →
    BijOn f (closure D) (closure A) ∧
    (∃ g : ℂ → ℂ, BiholomorphicPair D A f g) ∧
    ∀ U : Set ℂ, IsDomain U → SimplyConnectedSpace U → d.trace ⊆ U →
      f '' closure D ⊆ U

def c1JordanArgumentPrinciple_type : Prop :=
  ∀ (c : C(ParameterCircle, ℂ)) (D E Ω : Set ℂ) (f : ℂ → ℂ) (w : ℂ),
    Function.Injective c → HasRegularPoint c → JordanBoundarySides (range c) D E →
    closure D ⊆ Ω → HolomorphicOn Ω f → (∀ z ∈ range c, f z ≠ w) →
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ (∀ z ∈ D, winding (circleTraversal c) z = k) ∧
    ∃ n : ℕ, PreimageCount D f w n ∧
      ∀ hf : ContinuousOn f (range (circleTraversal c)),
        winding (imageTraversal (circleTraversal c) f hf) w = k * (n : ℤ)

def c1JordanImage_type : Prop :=
  ∀ (c d : C(ParameterCircle, ℂ)) (D E A B Ω : Set ℂ) (f : ℂ → ℂ),
    Function.Injective c → Function.Injective d → HasRegularPoint c → HasRegularPoint d →
    JordanBoundarySides (range c) D E → JordanBoundarySides (range d) A B →
    closure D ⊆ Ω → HolomorphicOn Ω f → (∀ t, d t = f (c t)) →
    BijOn f (closure D) (closure A) ∧
    (∃ g : ℂ → ℂ, BiholomorphicPair D A f g) ∧
    ∀ U : Set ℂ, IsDomain U → SimplyConnectedSpace U → range d ⊆ U →
      f '' closure D ⊆ U

def regularPointOfPiecewiseC1_type : Prop :=
  ∀ (c : C(ParameterCircle, ℂ)) (p : _root_.D12Complex.PiecewiseC1Path),
    Function.Injective c → p.path.a = 0 → p.path.b = 1 →
    EqOn p (lift c) (Icc (0 : ℝ) 1) → HasRegularPoint c

/-- The target may have its own regular parametrization. The induced
boundary traversal is allowed to have stationary points. -/
def jordanImageTrace_type : Prop :=
  ∀ (c d : RegularJordanLoop) (D E A B Ω : Set ℂ) (f : ℂ → ℂ),
    IsJordanSides c D E → IsJordanSides d A B → closure D ⊆ Ω → HolomorphicOn Ω f →
    InjOn f c.trace → f '' c.trace = d.trace →
    BijOn f (closure D) (closure A) ∧
    (∃ g : ℂ → ℂ, BiholomorphicPair D A f g) ∧
    ∀ U : Set ℂ, IsDomain U → SimplyConnectedSpace U → d.trace ⊆ U →
      f '' closure D ⊆ U

end Specs.YeChenExp.Jordan
