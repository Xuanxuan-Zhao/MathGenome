import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Polynomial.Eval.Defs

open scoped Manifold ContDiff

namespace LocalUniformity.CircleModelSpec

noncomputable section

/-- The real line as an additive Lie group, written multiplicatively for the shared interface. -/
def realLine : NilpotentLieGroup := by
  letI : Group ℝ := inferInstanceAs (Group (Multiplicative ℝ))
  exact
    { Model := ℝ
      G := ℝ
      group := inferInstance
      lieGroup :=
        { contMDiff_mul := by
            change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × ℝ => x.1 + x.2)
            exact contMDiff_fst.add contMDiff_snd
          contMDiff_inv := contDiff_neg.contMDiff }
      nilpotent := inferInstanceAs (Group.IsNilpotent (Multiplicative ℝ)) }

def integerLattice : Subgroup realLine.G :=
  (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup

/-- The degree and canonical coordinate of the usual circle. -/
structure StandardCircle (k : ℕ) where
  manifold : FilteredNilmanifold realLine k
  basis : AdaptedIntegralBasis manifold 1
  lattice_eq : manifold.lattice = integerLattice
  layer_eq : ∀ i, manifold.layer i = if i ≤ k then ⊤ else ⊥
  orderedChart_eq : ∀ x : ℝ, basis.orderedChart (x) 0 = x

abbrev StandardCircle.point {k : ℕ} (S : StandardCircle k) (x : ℝ) : S.manifold.Quotient :=
  QuotientGroup.mk (x)

def circleStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ S : StandardCircle k, S.basis.structureConstantsHeightAtMost 1

def polynomialPhaseStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ S : StandardCircle k,
    ∃ F : S.manifold.Quotient → ℂ,
      AtomSpec.IsFixedObservable S.basis F ∧
      (∀ t, F (S.point t) = additivePhase t) ∧
      ∀ P : Polynomial ℝ, P.natDegree ≤ k →
        ∃ g : S.manifold.AdaptedPolynomial,
          (∀ t : ℝ, FilteredLieGroup.AdaptedPolynomial.eval g t = P.eval t) ∧
          ∀ n : ℤ, AtomSpec.nilsequence F g n = additivePhase (P.eval (n : ℝ))

/-- Cyclic characters use the same observable as the real linear phases. -/
def cyclicCharacterStatement : Prop :=
  ∀ S : StandardCircle 1, ∃ F : S.manifold.Quotient → ℂ,
    AtomSpec.IsFixedObservable S.basis F ∧
    (∀ t, F (S.point t) = additivePhase t) ∧
    ∀ d : ℕ, 1 ≤ d → ∀ a : ℤ,
      ∃ g : S.manifold.AdaptedPolynomial, ∀ n : ℤ,
        FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ) = ((a : ℝ) * (n : ℝ) / (d : ℝ)) ∧
        AtomSpec.nilsequence F g n = additivePhase ((a : ℝ) * (n : ℝ) / (d : ℝ))

/-- On each interval between consecutive grid points the observable is affine.
The bound is uniform for every period up to D, including D = d. -/
def periodicStatement : Prop :=
  ∀ (S : StandardCircle 1) (D d : ℕ) (A : ℝ) (w : IntegerSequence),
    1 ≤ d → d ≤ D → 0 ≤ A → (∀ n, ‖w n‖ ≤ A) →
    Function.Periodic w (d : ℤ) →
    ∃ (F : S.manifold.Quotient → ℂ) (g : S.manifold.AdaptedPolynomial),
      (∀ x, ‖F x‖ ≤ A) ∧
      (∀ x y, ‖F x - F y‖ ≤ (2 * D * A) * S.basis.quotientDistance x y) ∧
      (∀ (n : ℤ) (s : ℝ), 0 ≤ s → s ≤ 1 →
        F (S.point (((n : ℝ) + s) / d)) = (1 - s) • w n + s • w (n + 1)) ∧
      (∀ t : ℝ, FilteredLieGroup.AdaptedPolynomial.eval g t = (t / (d : ℝ))) ∧
      ∀ n : ℤ, AtomSpec.nilsequence F g n = w n

/-- Positive arithmetic weights use the same degree-one orbit. -/
def arithmeticPeriodicStatement : Prop :=
  ∀ (S : StandardCircle 1) (D d : ℕ) (A : ℝ) (w : ArithmeticSequence),
    1 ≤ d → d ≤ D → 0 ≤ A → (∀ n : ℕ, 0 < n → ‖w n‖ ≤ A) →
    (∀ n : ℕ, 0 < n → w (n + d) = w n) →
    ∃ (F : S.manifold.Quotient → ℂ) (g : S.manifold.AdaptedPolynomial),
      (∀ x, ‖F x‖ ≤ A) ∧
      (∀ x y, ‖F x - F y‖ ≤ (2 * D * A) * S.basis.quotientDistance x y) ∧
      (∀ (n : ℕ) (s : ℝ), 0 < n → 0 ≤ s → s ≤ 1 →
        F (S.point (((n : ℝ) + s) / d)) = (1 - s) • w n + s • w (n + 1)) ∧
      (∀ t : ℝ, FilteredLieGroup.AdaptedPolynomial.eval g t = (t / (d : ℝ))) ∧
      ∀ n : ℕ, 0 < n → AtomSpec.nilsequence F g (n : ℤ) = w n

/-- Products use the product lattice and the termwise product filtration. The observable
is the product of the original observables on the two projected cosets. -/
def productStatement.{a, b, c, e} : Prop :=
  ∀ {N₁ : NilpotentLieGroup.{a,b}} {N₂ : NilpotentLieGroup.{c,e}}
    {k₁ k₂ d₁ d₂ : ℕ} {M₁ : FilteredNilmanifold N₁ k₁} {M₂ : FilteredNilmanifold N₂ k₂}
    (B₁ : AdaptedIntegralBasis M₁ d₁) (B₂ : AdaptedIntegralBasis M₂ d₂),
    ∃ (N : NilpotentLieGroup.{max a c,max b e}) (M : FilteredNilmanifold N (max k₁ k₂))
      (B : AdaptedIntegralBasis M (d₁ + d₂)) (φ : N.G ≃* N₁.G × N₂.G)
      (π₁ : M.Quotient → M₁.Quotient) (π₂ : M.Quotient → M₂.Quotient),
      Continuous φ ∧ Continuous φ.symm ∧
      (∀ x, x ∈ M.lattice ↔ (φ x).1 ∈ M₁.lattice ∧ (φ x).2 ∈ M₂.lattice) ∧
      (∀ i x, x ∈ M.layer i ↔ (φ x).1 ∈ M₁.layer i ∧ (φ x).2 ∈ M₂.layer i) ∧
      (∀ x, π₁ (QuotientGroup.mk x) = QuotientGroup.mk (φ x).1) ∧
      (∀ x, π₂ (QuotientGroup.mk x) = QuotientGroup.mk (φ x).2) ∧
      (∀ Q : ℝ, 1 ≤ Q → B₁.structureConstantsHeightAtMost Q →
        B₂.structureConstantsHeightAtMost Q → B.structureConstantsHeightAtMost Q) ∧
      (∀ x y, B₁.quotientDistance (π₁ x) (π₁ y) ≤ B.quotientDistance x y ∧
        B₂.quotientDistance (π₂ x) (π₂ y) ≤ B.quotientDistance x y) ∧
      (∀ (F₁ : M₁.Quotient → ℂ) (F₂ : M₂.Quotient → ℂ),
        AtomSpec.IsFixedObservable B₁ F₁ → AtomSpec.IsFixedObservable B₂ F₂ →
        AtomSpec.IsFixedObservable B (fun x => F₁ (π₁ x) * F₂ (π₂ x))) ∧
      ∀ (g₁ : M₁.AdaptedPolynomial) (g₂ : M₂.AdaptedPolynomial),
        ∃ g : M.AdaptedPolynomial, ∀ t : ℝ, φ (FilteredLieGroup.AdaptedPolynomial.eval g t) =
          (FilteredLieGroup.AdaptedPolynomial.eval g₁ t, FilteredLieGroup.AdaptedPolynomial.eval g₂ t)

end

end LocalUniformity.CircleModelSpec
