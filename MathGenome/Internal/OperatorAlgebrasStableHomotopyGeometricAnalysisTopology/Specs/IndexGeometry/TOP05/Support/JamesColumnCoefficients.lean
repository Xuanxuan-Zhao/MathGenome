import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnStages
noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations
namespace JamesColumnCoefficientsSpec
open TriangleSpec JamesPowerOperationsSpec ModOperationsSpec TheoriesSpec MonoidalCategory MilnorSpec
set_option maxHeartbeats 900000
def result : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (P : Presentation.{0}) [Preadditive Ho.{0}],
    letI := P.derived
    letI := P.braiding
    ∀ hF : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p)),
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hF))
    ∀ [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      derivedProduct P p hF M →
      Duality E S (field.{0} p) → presentation E S u m p a →
      ∀ i : ℕ, 0 < i → JamesPowerColumns.Cells.Sequence.StableIncidence (p*i) →
        ∀ h : IsCGWH (JamesSplittingSpec.power (p*i) 1),
        let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
        let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        ∀ k : ℕ, k ≤ i → Bar.Comparison p (p*i) (2*i-k) (S k ⟶ E ⊗ X)

end JamesColumnCoefficientsSpec
end IndexGeometry.TOP05.JamesPowerOperations
