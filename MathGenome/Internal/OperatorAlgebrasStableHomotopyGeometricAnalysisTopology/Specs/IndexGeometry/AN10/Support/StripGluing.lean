import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.KmsDef

namespace IndexGeometry.AN10.StripGluing.Spec
open IndexGeometry.AN10.Star.Spec
universe u

def unique : Prop :=
  ∀ (a b : ℝ), a < b → ∀ f g : ℂ → ℂ,
    ContinuousOn f {z : ℂ | a ≤ z.im ∧ z.im ≤ b} →
    DifferentiableOn ℂ f {z : ℂ | a < z.im ∧ z.im < b} →
    ContinuousOn g {z : ℂ | a ≤ z.im ∧ z.im ≤ b} →
    DifferentiableOn ℂ g {z : ℂ | a < z.im ∧ z.im < b} →
    ((∀ z : ℂ, z.im = a → f z = g z) ∨ (∀ z : ℂ, z.im = b → f z = g z)) →
    Set.EqOn f g {z : ℂ | a ≤ z.im ∧ z.im ≤ b}

def constant : Prop :=
  ∀ f : ℂ → ℂ, (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 → ‖f z‖ ≤ C) →
    ContinuousOn f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1} →
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im ∧ z.im < 1} →
    (∀ t : ℝ, f t = f (t + Complex.I)) →
    ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 → f z = f 0

def invariant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (Operator H)) (hM : C05.Spec.isVonNeumann H M)
    (φ : M →L[ℂ] ℂ) (α : ℝ → M ≃⋆ₐ[ℂ] M),
    D03.Spec.IsUpperKMS H M hM φ α → ∀ (t : ℝ) (x : M), φ (α t x) = φ x

end IndexGeometry.AN10.StripGluing.Spec
