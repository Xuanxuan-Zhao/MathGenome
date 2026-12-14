import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CircleModel
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
open scoped BigOperators

namespace LocalUniformity.CircleSpec

noncomputable section

open CircleModelSpec

/-- The local absolute supremum over unrestricted real polynomial phases. -/
def localPolynomialCorrelation (j : ℕ) (f : ArithmeticSequence) (x H : ℝ) : ℝ :=
  ⨆ P : {P : Polynomial ℝ // P.natDegree ≤ j - 1},
    ‖∑ n ∈ (ShortInterval.mk x H).integers,
      zeroExtend f n * additivePhase (P.val.eval (n : ℝ))‖

/-- The normalized polynomial correlation of §13, for j ≥ 2. -/
def polynomialCorrelation (j : ℕ) (f : ArithmeticSequence) (X H : ℝ) : ℝ :=
  (1 / (X * H)) *
    ∫ x in Set.Icc X (2 * X), localPolynomialCorrelation j f x H

def localPolynomialCorrelationType := ℕ → ArithmeticSequence → ℝ → ℝ → ℝ
def polynomialCorrelationType := ℕ → ArithmeticSequence → ℝ → ℝ → ℝ

/-- The same fixed circle and observable work at every centre and scale. -/
def polynomialCircleStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    ∃ (S : StandardCircle (j - 1)) (F : S.manifold.Quotient → ℂ),
      AtomSpec.IsFixedObservable S.basis F ∧
      (∀ t, F (S.point t) = additivePhase t) ∧
      ∀ f : ArithmeticSequence,
        (∀ H, Measurable fun x => localPolynomialCorrelation j f x H) ∧
        (∀ x H, localPolynomialCorrelation j f x H = AtomSpec.localCorrelation F f x H) ∧
        ∀ X H : ℝ, 0 < H → H ≤ X →
          IntegrableOn (fun x => localPolynomialCorrelation j f x H) (Set.Icc X (2 * X)) ∧
          polynomialCorrelation j f X H = (1 / (X * H)) * AtomSpec.localUniformity F f X H

/-- Absorb a fixed periodic weight into a normalized observable on the product
with a degree-one circle. The factor and product data precede all windows and tests. -/
def periodicProductStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F → ∀ w : ArithmeticSequence, BoundedPeriodic w →
    ∃ (p : ℕ) (A : ℝ) (S : StandardCircle 1)
      (W : S.manifold.Quotient → ℂ) (gW : S.manifold.AdaptedPolynomial)
      (N' : NilpotentLieGroup.{u,v}) (M' : FilteredNilmanifold N' (max k 1))
      (B' : AdaptedIntegralBasis M' (d + 1)) (φ : N'.G ≃* N.G × realLine.G)
      (π₁ : M'.Quotient → M.Quotient) (π₂ : M'.Quotient → S.manifold.Quotient),
      1 ≤ p ∧ 0 ≤ A ∧ (∀ n : ℕ, 0 < n → w (n + p) = w n) ∧
      (∀ n : ℕ, 0 < n → ‖w n‖ ≤ A) ∧
      (∀ x, ‖W x‖ ≤ A) ∧
      (∀ x y, ‖W x - W y‖ ≤ (2 * p * A) * S.basis.quotientDistance x y) ∧
      (∀ (n : ℕ) (s : ℝ), 0 < n → 0 ≤ s → s ≤ 1 →
        W (S.point (((n : ℝ) + s) / p)) = (1 - s) • w n + s • w (n + 1)) ∧
      (∀ t : ℝ, FilteredLieGroup.AdaptedPolynomial.eval gW t = t / (p : ℝ)) ∧
      Continuous φ ∧ Continuous φ.symm ∧
      (∀ x, x ∈ M'.lattice ↔ (φ x).1 ∈ M.lattice ∧ (φ x).2 ∈ S.manifold.lattice) ∧
      (∀ i x, x ∈ M'.layer i ↔ (φ x).1 ∈ M.layer i ∧ (φ x).2 ∈ S.manifold.layer i) ∧
      (∀ x, π₁ (QuotientGroup.mk x) = QuotientGroup.mk (φ x).1) ∧
      (∀ x, π₂ (QuotientGroup.mk x) = QuotientGroup.mk (φ x).2) ∧
      let F' := fun x => F (π₁ x) * AtomSpec.normalizeObservable W A (π₂ x)
      AtomSpec.IsFixedObservable B' F' ∧
      (∀ g : M.AdaptedPolynomial, ∃ g' : M'.AdaptedPolynomial,
        (∀ t : ℝ, φ (FilteredLieGroup.AdaptedPolynomial.eval g' t) =
          (FilteredLieGroup.AdaptedPolynomial.eval g t,
            FilteredLieGroup.AdaptedPolynomial.eval gW t)) ∧
        ∀ n : ℕ, 0 < n →
          ((max 1 A : ℝ) : ℂ) * AtomSpec.nilsequence F' g' (n : ℤ) =
            w n * AtomSpec.nilsequence F g (n : ℤ)) ∧
      ∀ f : ArithmeticSequence,
        (∀ H, Measurable fun x => AtomSpec.localCorrelation F (fun n => f n * w n) x H) ∧
        (∀ x H, AtomSpec.localCorrelation F (fun n => f n * w n) x H ≤
          max 1 A * AtomSpec.localCorrelation F' f x H) ∧
        ∀ X H : ℝ, 0 < H → H ≤ X →
          IntegrableOn (fun x => AtomSpec.localCorrelation F (fun n => f n * w n) x H)
            (Set.Icc X (2 * X)) ∧
          AtomSpec.localUniformity F (fun n => f n * w n) X H ≤
            max 1 A * AtomSpec.localUniformity F' f X H

end

end LocalUniformity.CircleSpec
