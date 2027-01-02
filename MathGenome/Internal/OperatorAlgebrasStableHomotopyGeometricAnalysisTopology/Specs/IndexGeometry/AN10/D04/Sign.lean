import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.SpectralTails

open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09 Set
namespace IndexGeometry.AN10.Sign.Spec
universe u v

/-- The nonnegative projection includes the atom at zero. The sign is
the difference of the two strict half-line projections. -/
def compactCommutators : Prop :=
  ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : Operator ℂ H H),
    Triple.Spec.SpectralTriple π D →
    (∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = D) ∧
    ∀ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = D →
      let P := E (Ici 0)
      let F := E (Ioi 0) - E (Iio 0)
      (∀ a : A, IsCompactOperator (P * π a - π a * P)) ∧
      (∀ b ∈ Triple.Spec.B π, IsCompactOperator (P * b - b * P)) ∧
      ∀ γ, Triple.Spec.Grading π D γ →
        star F = F ∧ γ * F = -(F * γ) ∧
        (∀ x : D.domain, D x = 0 → F x = 0) ∧
        F ^ 2 - (1 : H →L[ℂ] H) = -E {0} ∧ IsCompactOperator ((F ^ 2 - 1 : H →L[ℂ] H)) ∧
        (∀ a : A, IsCompactOperator (F * π a - π a * F)) ∧
        (∀ b ∈ Triple.Spec.B π, IsCompactOperator (F * b - b * F))

end IndexGeometry.AN10.Sign.Spec
