import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Dimension
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Polynomial.Order

namespace Specs.JointGeometry.GEO13_TameDerivative

open Set Filter Topology GEO13_OMin GEO13_Dimension
universe v w

theorem realIsRealClosed : IsRealClosed ℝ := by
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    exact ⟨Real.sqrt x, (Real.mul_self_sqrt hx).symm⟩
  · intro p hp
    by_contra! hn
    have noRoots (x : ℝ) : ¬ p.IsRoot x := hn x
    rcases le_total 0 p.leadingCoeff with h | h
    · have h₁ := p.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
        (x := 0) (fun y hy => (noRoots y hy).elim) h
      have h₂ := p.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
        (x := 0) (fun y hy => (noRoots y hy).elim) h
      simp [hp.neg_one_pow] at h₂
      exact (not_lt_of_ge h₁.le) h₂
    · have h₁ := p.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
        (x := 0) (fun y hy => (noRoots y hy).elim) h
      have h₂ := p.negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos
        (x := 0) (fun y hy => (noRoots y hy).elim) h
      simp [hp.neg_one_pow] at h₂
      exact (not_lt_of_ge h₂.le) h₁

/-- Coordinate partial derivative in the spatial variable. -/
noncomputable def spatialPartial {n : ℕ} (h : (Fin n → ℝ) × ℝ → ℝ)
    (i : Fin n) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  fderiv ℝ h (y, t) (Pi.single i 1, 0)

/-- The exceptional locus for a spatial partial has dimension less than the
dimension of the open box. The graph and all limits use only the stated domain. -/
def tameDerivativeStatement : Prop :=
  letI := realIsRealClosed
  ∀ (E : Expansion.{0,v,w} ℝ), IsOMinimal E →
  ∀ {n : ℕ} {a b : Fin n → ℝ} {δ : ℝ} (h : (Fin n → ℝ) × ℝ → ℝ),
    0 < δ →
    Definable E {z : (Fin n ⊕ (Fin 1 ⊕ Fin 1)) → ℝ |
      z ∘ Sum.inl ∈ openBox a b ∧ z (.inr (.inl 0)) ∈ Ioo 0 δ ∧
      h (z ∘ Sum.inl, z (.inr (.inl 0))) = z (.inr (.inr 0))} →
    ContDiffOn ℝ 1 h (openBox a b ×ˢ Ioo 0 δ) →
    (∀ y ∈ openBox a b, Tendsto (fun t => h (y, t)) (𝓝[>] 0) (𝓝 0)) →
    ∀ i : Fin n,
      let bad := {y ∈ openBox a b |
        ¬ Tendsto (spatialPartial h i y) (𝓝[>] 0) (𝓝 0)}
      Definable E bad ∧ intrinsicDimension E bad < (n : WithBot ℕ)

end Specs.JointGeometry.GEO13_TameDerivative
