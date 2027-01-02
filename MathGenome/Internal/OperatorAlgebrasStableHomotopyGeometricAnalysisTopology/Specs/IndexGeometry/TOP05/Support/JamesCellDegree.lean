import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesCellDisks

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesCellDegreeSpec
open JamesCellDisksSpec JamesSplittingSpec TriangleSpec Sequential

def result : Prop :=
  ∀ [Preadditive CatSp] (d : ℕ) [NeZero d], 2 ≤ d →
    ∀ (m : ℕ) (f : BasedMap (Rim (d+1)) (BallSphere d)), Sheets m f →
    ∀ (h : IsCGWH (Rim (d+1))) (k : IsCGWH (BallSphere d))
      (S : Spc), S.obj = sphereSpectrum →
    ∀ (α : L.obj (suspensionSpectrumOf ⟨Rim (d+1), h⟩) ≅ ConnectivitySpec.sphere S d)
      (β : L.obj (suspensionSpectrumOf ⟨BallSphere d, k⟩) ≅ ConnectivitySpec.sphere S d),
    ∃ z : ℤ, z.natAbs = m ∧
      α.inv ≫ L.map (freeMap (X := ⟨Rim (d+1), h⟩) (Y := ⟨BallSphere d, k⟩) f) ≫ β.hom =
        z • 𝟙 (ConnectivitySpec.sphere S d)

end IndexGeometry.TOP05.JamesCellDegreeSpec
