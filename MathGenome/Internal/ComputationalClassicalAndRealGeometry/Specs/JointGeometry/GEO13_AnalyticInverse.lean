import Mathlib.Analysis.Calculus.FDeriv.Analytic

open Set

namespace Specs.JointGeometry

/-- Local analytic inversion on open neighborhoods in real Banach spaces,
in particular in finite-dimensional real coordinate spaces. -/
def analyticInverse : Prop :=
  ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : Set X} {f : X → Y} {a : X} {A : X ≃L[ℝ] Y},
    IsOpen U → a ∈ U → AnalyticOnNhd ℝ f U →
    HasFDerivAt f (A : X →L[ℝ] Y) a →
    ∃ e : OpenPartialHomeomorph X Y,
      (e : X → Y) = f ∧ a ∈ e.source ∧ f a ∈ e.target ∧ e.source ⊆ U ∧
        AnalyticOnNhd ℝ e e.source ∧ AnalyticOnNhd ℝ e.symm e.target

/-- On a product of open neighborhoods the zero locus is exactly the
graph of an analytic branch through the given zero. -/
def analyticImplicit : Prop :=
  ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {U : Set (X × Y)} {F : X × Y → Z} {a : X} {b : Y} {B : Y ≃L[ℝ] Z},
    IsOpen U → (a, b) ∈ U → AnalyticOnNhd ℝ F U → F (a, b) = 0 →
    HasFDerivAt (fun y => F (a, y)) (B : Y →L[ℝ] Z) b →
    ∃ (V : Set X) (W : Set Y) (g : X → Y),
      IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ b ∈ W ∧ V ×ˢ W ⊆ U ∧
        g a = b ∧ AnalyticOnNhd ℝ g V ∧ MapsTo g V W ∧
        ∀ x ∈ V, ∀ y ∈ W, F (x, y) = 0 ↔ y = g x

end Specs.JointGeometry
