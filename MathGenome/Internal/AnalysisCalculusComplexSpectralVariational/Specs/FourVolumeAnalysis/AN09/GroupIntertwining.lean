import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_09

open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone
namespace FourVolumeAnalysis.AN09.GroupIntertwiningSpec
universe u v

/-- Intertwining at all times for the Stone exponentials of the given
real resolutions implies intertwining of the entire bounded calculus
and of the generators on the free domain. -/
def statement : Prop :=
  ∀ {H₀ : Type u} {H : Type v}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ : Operator ℂ H₀ H₀) (A : Operator ℂ H H),
    SymmetricSpec.selfAdjoint A₀ → SymmetricSpec.selfAdjoint A →
    ∀ (F : ProjectionValuedMeasure ℝ H₀) (E : ProjectionValuedMeasure ℝ H),
    PVMSpec.pvmIntegralValue F Complex.ofReal = A₀ →
    PVMSpec.pvmIntegralValue E Complex.ofReal = A →
    ∀ W : H₀ →L[ℂ] H,
    (∀ (t : ℝ) (x : H₀), E.spectralIntegral (exponentialSymbol t) (W x) =
      W (F.spectralIntegral (exponentialSymbol t) x)) →
    (∀ B : Set ℝ, MeasurableSet B → ∀ x, E B (W x) = W (F B x)) ∧
    (∀ f : ℝ → ℂ, Spec.IsBoundedMeasurable f → ∀ x,
      E.spectralIntegral f (W x) = W (F.spectralIntegral f x)) ∧
    ∀ x : A₀.domain, ∃ hx : W x ∈ A.domain, A ⟨W x, hx⟩ = W (A₀ x)

end FourVolumeAnalysis.AN09.GroupIntertwiningSpec
