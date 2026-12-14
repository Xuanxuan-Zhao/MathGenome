import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvCommonModel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ErrS
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModelAlgebra

namespace LocalUniformity.RealizeRestrictionSpec

open InvCommonModelSpec InvRankDataSpec InvSizeSpec
open scoped BigOperators

universe u v

/-- The restriction and exact error removal in Appendices R and S, on the
same Lie filtration and with the original fixed two-variable test. -/
structure Prepared {t l C N : ℕ} {A : ℝ} (f : IntegerSequence) (H : Finset ℕ)
    (φ : ShiftTest.{u,v} t) (M : CommonModel.{u,v} t l) (K : Finset ℕ) where
  representative : M.group.G
  lattice : IsLattice (M.manifold.lattice.map (MulAut.conj representative).toMonoidHom)
  rational : ∀ i, IsLattice
    ((M.manifold.lattice.map (MulAut.conj representative).toMonoidHom).subgroupOf
      (M.manifold.layer i))
  basis : AdaptedIntegralBasis (ErrSSpec.replaceLattice M.manifold _ lattice rational) M.dimension
  modelBounds : InvExtensionSpec.ControlledModel basis A C
  rank : RankAtMost M.manifold l
  frequencyIntegral : InvPolySpec.IntegralFrequency
    (ErrSSpec.replaceLattice M.manifold _ lattice rational) M.frequency
  centralBounds : InvUnitSpec.ControlledCentralBasis basis A C M.centralBasis
  frequencyHeight : InvVerticalSpec.FrequencyHeight M.centralBasis (Q A C) M.frequency
  subset : K ⊆ H
  density : Dense A C K.card N
  fixedTest : φ.IsControlled A C
  fourShift : HasFourShiftProperty A C K φ
  period : ℕ
  index₁ : ℤ
  index₂ : ℤ
  periodPositive : 0 < period
  periodBound : (period : ℝ) ≤ Q A C
  index₁Bound : |(index₁ : ℝ)| ≤ Q A C
  index₂Bound : |(index₂ : ℝ)| ≤ Q A C
  trajectory : ℕ → M.manifold.AdaptedPolynomial
  observable : ℕ → (ErrSSpec.replaceLattice M.manifold _ lattice rational).Quotient → ℂ
  lifts : InvTagsSpec.CoefficientLifts basis A C
  W : ∀ i, Submodule ℝ (CoefficientSpace M.manifold i)
  L : ∀ i, Submodule ℝ (CoefficientSpace M.manifold i)
  P : ∀ i, Submodule ℝ (CoefficientSpace M.manifold i)
  linear_le : ∀ i, L i ≤ W i
  petal_le : ∀ i, P i ≤ W i
  petalCondition : InvTagModelSpec.PetalCondition M.manifold.toFilteredLieGroup M.frequency W L P
  spaceBounds : ∀ i : Fin (t + 1), 0 < i.val →
    InvTagModelSpec.ControlledLiftedSpace lifts i (W i) ∧
    InvTagModelSpec.ControlledLiftedSpace lifts i (L i) ∧
    InvTagModelSpec.ControlledLiftedSpace lifts i (P i)
  count : ℕ
  countBound : ControlledCount A C count
  β : Fin count → ℝ
  lo : Fin count → ℝ
  hi : Fin count → ℝ
  window : ∀ j, 0 ≤ lo j ∧ lo j < hi j ∧ hi j ≤ 1 ∧ hi j - lo j ≤ 1 / 20
  constant : ∀ i : Fin (t + 1), CoefficientSpace M.manifold i
  amplitude : ∀ i : Fin (t + 1), Fin count → CoefficientSpace M.manifold i
  petal : ∀ i : Fin (t + 1), ℕ → CoefficientSpace M.manifold i
  constant_mem : ∀ i : Fin (t + 1), constant i ∈ W i
  amplitude_mem : ∀ (i : Fin (t + 1)) j, amplitude i j ∈ L i
  petal_mem : ∀ h ∈ K, ∀ i : Fin (t + 1), petal i h ∈ P i
  fractional_mem : ∀ h ∈ K, ∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Ico (lo j) (hi j)
  fractional_add : ∀ b : Fin 4 → ℕ, (∀ j, b j ∈ K) → b 0 + b 1 = b 2 + b 3 →
    ∀ j, Int.fract (β j * (b 0 : ℝ)) + Int.fract (β j * (b 1 : ℝ)) =
      Int.fract (β j * (b 2 : ℝ)) + Int.fract (β j * (b 3 : ℝ))
  normalized : ∀ h ∈ K, (trajectory h).eval M.manifold 0 = 1
  coefficient_eq : ∀ h ∈ K, ∀ i : Fin (t + 1),
    projectedCoefficient (trajectory h) i = constant i +
      (∑ j, Int.fract (β j * (h : ℝ)) • amplitude i j) + petal i h
  observableBounds : ∀ h ∈ K, InvMultidegreeDataSpec.ControlledObservable basis A C (observable h)
  vertical : ∀ h ∈ K, InvPolySpec.HasVerticalFrequency
    (ErrSSpec.replaceLattice M.manifold _ lattice rational) M.frequency (observable h)
  mean : ∀ h ∈ K, LargeMean A C (finiteAverage (initialSegment N) fun n =>
    derivative N f h n * φ.eval h n * ErrSSpec.linearMode N period index₁ index₂ n *
      observable h (QuotientGroup.mk ((trajectory h).eval M.manifold n)))

def restrictionStatement : Prop :=
  ∀ (t l C : ℕ), 1 ≤ l → l ≤ t → ∃ D length : ℕ,
    ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A length N →
    ∀ (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{u,v} t) (M : CommonModel.{u,v} t l),
      CommonCorrelationOn A C N f H φ M → M.frequency ≠ 0 →
      ∃ K : Finset ℕ, Nonempty (Prepared (A := A) (N := N) (C := D) f H φ M K)

end LocalUniformity.RealizeRestrictionSpec
