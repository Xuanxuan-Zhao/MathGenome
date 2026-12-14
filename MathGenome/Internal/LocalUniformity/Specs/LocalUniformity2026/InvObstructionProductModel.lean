import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvObstruction

namespace LocalUniformity.InvObstructionProductModelSpec

open InvObstructionSpec InvSizeSpec InvPolarizeSpec InvMultidegreeDataSpec PolarSpec

universe a b

/-- The two selected affine trajectories and the supplied lower factor
share an ordinary product model. Each chart projection contracts the
quotient distance, and the top basis is a restriction of the ambient basis. -/
def assembleStatement : Prop :=
  ∀ {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ}
    {cp C cr e : ℕ} (P : PolarizedTests φ η A cp)
    {R : NilpotentLieGroup.{0,0}} {Y : FilteredNilmanifold R (j + 1)}
    (E : AdaptedIntegralBasis Y e)
    (q : InvPolySpec.AdaptedPolynomial Y.toFilteredLieGroup (freeDim j))
    (F : Y.Quotient → ℂ)
    (i₁ i₂ : Fin (j + 1).factorial → Fin P.m),
    2 ≤ A → ControlledCount A cr e → E.structureConstantsHeightAtMost (Q A cr) →
    max cp cr + 2 ≤ C →
    ∃ X : ObstructionModel P C,
      X.coord₁ = i₁ ∧ X.coord₂ = i₂ ∧
      (∀ i, ∃ l, (X.topBasis i : X.group.Algebra) = X.basis.basis l) ∧
      (∀ x, X.lowerObservable (QuotientGroup.mk (X.lowerPolynomial.eval x)) =
        F (QuotientGroup.mk (q.eval x))) ∧
      (∀ x y,
        P.grid.basis.quotientDistance (X.project₁ x) (X.project₁ y) ≤ X.basis.quotientDistance x y ∧
        P.grid.basis.quotientDistance (X.project₂ x) (X.project₂ y) ≤ X.basis.quotientDistance x y) ∧
      ∃ B' : AdaptedIntegralBasis X.lowerSpace e,
        (ControlledObservable E A cr F → ControlledObservable B' A cr X.lowerObservable) ∧
        ∀ x y, B'.quotientDistance (X.projectLower x) (X.projectLower y) ≤ X.basis.quotientDistance x y

end LocalUniformity.InvObstructionProductModelSpec
