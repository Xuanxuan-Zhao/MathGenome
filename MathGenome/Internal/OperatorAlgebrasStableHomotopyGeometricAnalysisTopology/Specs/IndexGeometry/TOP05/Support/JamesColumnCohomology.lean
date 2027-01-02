import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesBonds

open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesColumnCohomologySpec
open TriangleSpec JamesSplittingSpec

def result : Prop :=
  ∀ [a : Preadditive CatSp] (p : ℕ), p.Prime →
  ∀ (n : ℕ) (h : IsCGWH (power (p*(n+1)) 1)),
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨power (p*(n+1)) 1,h⟩)
    let d := (n+1)*(p*2-2)
    (∀ (G : Type) [AddCommGroup G] (hG : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB G)),
      (∀ m : ℕ, ¬p ∣ m → Function.Bijective (fun x : G => m • x)) →
      ∀ f : W ⟶ susp d (OrthogonalSpec.restrict (EMSpec.HSp hG)), p • f = 0) ∧
    (∀ hG : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (ZMod p)),
      Nonempty (ZMod p ≃+ (W ⟶ susp d (OrthogonalSpec.restrict (EMSpec.HSp hG)))))

end IndexGeometry.TOP05.JamesColumnCohomologySpec
