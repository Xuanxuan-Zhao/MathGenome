import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvObstruction

namespace LocalUniformity.InvObstructionCharactersSpec

open InvObstructionSpec PolarSpec InvPolarizeSpec InvMultidegreeDataSpec InvSizeSpec

universe a b

/-- The factorial product on the first two factors has the unscaled top-tag
character on the first factor and its inverse on the second. -/
def taggedProductFrequencyStatement : Prop :=
  productFrequencyStatement.{a,b}

/-- Quantitative control and exact characters on the same supplied product.
The estimate exponent `D` can be chosen using just `j`, `cp`, and `cl`.
The model construction exponent `C` is independent of these estimates. -/
def modelCharactersStatement : Prop :=
  ∀ j cp cl : ℕ, ∃ D : ℕ,
  ∀ {G : NilpotentLieGroup.{a,b}} {k C : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ}
    {P : PolarizedTests φ η A cp} (X : ObstructionModel P C)
    {e : ℕ} (E : AdaptedIntegralBasis X.lowerSpace e),
    2 ≤ A →
    (∀ i, ∃ l, (X.topBasis i : X.group.Algebra) = X.basis.basis l) →
    (∀ x y, P.grid.basis.quotientDistance (X.project₁ x) (X.project₁ y) ≤
      X.basis.quotientDistance x y) →
    (∀ x y, P.grid.basis.quotientDistance (X.project₂ x) (X.project₂ y) ≤
      X.basis.quotientDistance x y) →
    (∀ x y, E.quotientDistance (X.projectLower x) (X.projectLower y) ≤
      X.basis.quotientDistance x y) →
    ControlledObservable E A cl X.lowerObservable →
    ControlledObservable X.basis A D X.observable ∧
    InvPolySpec.HasVerticalFrequency X.space X.frequency X.observable ∧
    InvVerticalSpec.FrequencyHeight X.topBasis (Q A D) X.frequency ∧
    X.frequency = (((j + 2) * (j + 1).factorial : ℕ) : ℝ) • X.swapFrequency ∧
    InvVerticalSpec.FrequencyHeight X.topBasis (Q A D) X.swapFrequency ∧
    ∀ a b : Fin P.m₀, ControlledObservable X.basis A D (X.swapObservable a b) ∧
      InvPolySpec.HasVerticalFrequency X.space X.swapFrequency (X.swapObservable a b) ∧
      ∀ x, X.swapObservable a b (QuotientGroup.mk (X.polynomial.eval x)) =
        rescaledValue P (fun i => (polarizedForms j true i).eval x) a *
          conjugate (rescaledValue P (fun i => (polarizedForms j false i).eval x) b)

end LocalUniformity.InvObstructionCharactersSpec
