import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Triple

open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09
namespace IndexGeometry.AN10.SpectralTails.Spec
universe u v

def estimates : Prop :=
  ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : Operator ℂ H H),
    Triple.Spec.SpectralTriple π D →
    ∀ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = D →
      (∀ B : Set ℝ, MeasurableSet B → Bornology.IsBounded B →
        FiniteDimensional ℂ (E B).toLinearMap.range) ∧
      ∀ (a : A) (C : H →L[ℂ] H), Triple.Spec.BoundedCommutator D (π a) C →
        ∀ R : ℝ, 0 < R →
          ‖E (Set.Ici R) * π a * E (Set.Iic (-R))‖ ≤ ‖C‖ / (2 * R) ∧
          ‖E (Set.Iic (-R)) * π a * E (Set.Ici R)‖ ≤ ‖C‖ / (2 * R)

end IndexGeometry.AN10.SpectralTails.Spec
