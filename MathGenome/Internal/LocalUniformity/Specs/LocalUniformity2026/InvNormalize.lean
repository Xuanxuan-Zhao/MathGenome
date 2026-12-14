import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPoly
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids

namespace LocalUniformity.InvNormalizeSpec

open InvPolySpec InvSizeSpec

universe u v

variable {N : NilpotentLieGroup.{u,v}} {k r d : ℕ} {M : FilteredNilmanifold N k}

def BoundedObservable (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ)
    (f : M.Quotient → ℂ) : Prop :=
  (∀ x, ‖f x‖ ≤ Q A C) ∧
  ∀ x y, ‖f x - f y‖ ≤ Q A C * B.quotientDistance x y

/-- The initial representative and the translate of the observable, with its
existing central characters and all integer samples retained. -/
def InitialReduction (B : AdaptedIntegralBasis M d) (A : ℝ) (D : ℕ)
    (p p₀ : AdaptedPolynomial M.toFilteredLieGroup r) (a : N.G)
    (f : M.Quotient → ℂ) : Prop :=
  ‖ChartSpec.logCoords B.basis a‖ ≤ Q A D ∧
  B.chainDistance 1 a ≤ Q A D ∧
  (∃ γ : M.lattice, ∀ x, p.eval x = a * p₀.eval x * γ) ∧
  p₀.eval 0 = 1 ∧
  BoundedObservable B A D (fun x => f (a • x)) ∧
  (∀ n : Fin r → ℤ,
    f (a • (QuotientGroup.mk (p₀.eval (fun i => (n i : ℝ))) : M.Quotient)) =
      f (QuotientGroup.mk (p.eval (fun i => (n i : ℝ))))) ∧
  ∀ (T : Submodule ℝ N.Algebra) (η : T →ₗ[ℝ] ℝ),
    HasVerticalFrequency M η f → HasVerticalFrequency M η (fun x => f (a • x))

def initialReductionStatement : Prop :=
  ∀ s k r C : ℕ, ∃ D : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A : ℝ) (H : ℕ), 2 ≤ A → ControlledCount A C d →
    1 ≤ H → (H : ℝ) ≤ Q A C → ChartSpec.RationalBasis B.basis H →
    N.lowerCentral (s + 1) = ⊥ →
    ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r) (f : M.Quotient → ℂ),
      BoundedObservable B A C f →
      ∃ (p₀ : AdaptedPolynomial M.toFilteredLieGroup r) (a : N.G),
        InitialReduction B A D p p₀ a f ∧
        ∀ β : MultiIndex r k, 0 < totalDegree β.val →
          horizontalProjection N (p₀.coefficient β) = horizontalProjection N (p.coefficient β)

/-- Normalization by one bounded left factor and an adapted right factor
taking values in the lattice on the entire integer grid. -/
def normalizationStatement : Prop :=
  ∀ s k r C : ℕ, ∃ D : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A : ℝ) (H : ℕ), 2 ≤ A → ControlledCount A C d →
    1 ≤ H → (H : ℝ) ≤ Q A C → ChartSpec.RationalBasis B.basis H →
    N.lowerCentral (s + 1) = ⊥ →
    ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r) (f : M.Quotient → ℂ),
      BoundedObservable B A C f →
      ∃ (p' latticeFactor : AdaptedPolynomial M.toFilteredLieGroup r) (a : N.G),
        ‖ChartSpec.logCoords B.basis a‖ ≤ Q A D ∧ B.chainDistance 1 a ≤ Q A D ∧
        (∀ x, p.eval x = a * p'.eval x * latticeFactor.eval x) ∧
        (∀ n : Fin r → ℤ, latticeFactor.eval (fun i => (n i : ℝ)) ∈ M.lattice) ∧
        p'.eval 0 = 1 ∧
        (∀ (β : MultiIndex r k) (j : Fin d), |B.basis.repr (p'.coefficient β) j| ≤ Q A D) ∧
        BoundedObservable B A D (fun x => f (a • x)) ∧
        (∀ n : Fin r → ℤ,
          f (a • (QuotientGroup.mk (p'.eval (fun i => (n i : ℝ))) : M.Quotient)) =
            f (QuotientGroup.mk (p.eval (fun i => (n i : ℝ))))) ∧
        (∀ (T : Submodule ℝ N.Algebra) (η : T →ₗ[ℝ] ℝ),
          HasVerticalFrequency M η f → HasVerticalFrequency M η (fun x => f (a • x))) ∧
        ∀ (m : ℕ) (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)),
          ControlledHorizontalCoordinates B A C c →
          ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A D ∧
            ∀ (β : MultiIndex r k), 0 < totalDegree β.val → ∀ j : Fin m, ∃ z : ℤ,
              (q : ℝ) * c (horizontalProjection N (p'.coefficient β - p.coefficient β)) j =
                (z : ℝ)

end LocalUniformity.InvNormalizeSpec
