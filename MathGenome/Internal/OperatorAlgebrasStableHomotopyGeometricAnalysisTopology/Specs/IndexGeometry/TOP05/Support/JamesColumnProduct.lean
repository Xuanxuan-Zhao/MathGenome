import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesBonds

open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesColumnProductSpec
open TriangleSpec JamesSplittingSpec

def result : Prop :=
  ∀ [a : Preadditive CatSp] (p : ℕ), p.Prime →
  ∀ (S : Spc), S.obj = sphereSpectrum →
  ∀ (n : ℕ) (h : IsCGWH (power (p*(n+1)) 1))
    (k : IsCGWH (power (p*(0+1)) 1)) (l : IsCGWH (power (p*(n+1+1)) 1))
    (hG : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (ZMod p))),
    let K := L.obj (Sequential.suspensionSpectrumOf ⟨power (p*(n+1)) 1,h⟩)
    let A := L.obj (Sequential.suspensionSpectrumOf ⟨power (p*(0+1)) 1,k⟩)
    let B := L.obj (Sequential.suspensionSpectrumOf ⟨power (p*(n+1+1)) 1,l⟩)
    let d := fun i : ℕ => (i+1)*(p*2-2)
    ∃ (F : CatSp ⥤ CatSp) (m : F.obj A ⟶ B),
      F.IsLeftAdjoint ∧ Nonempty (F.obj (ConnectivitySpec.sphere S 0) ≅ K) ∧
      (∀ {U V : Spc} (f : U ⟶ V), ∃ (M N : Spc) (g : M ⟶ N),
        Nonempty (F.obj (L.obj U) ≅ L.obj M) ∧ Nonempty (F.obj (L.obj V) ≅ L.obj N) ∧
        Nonempty (F.obj (L.obj (convenientMappingCofiber f)) ≅ L.obj (convenientMappingCofiber g))) ∧
      ∀ x : B ⟶ susp (d n + d 0) (OrthogonalSpec.restrict (EMSpec.HSp hG)),
        x ≠ 0 → m ≫ x ≠ 0

end IndexGeometry.TOP05.JamesColumnProductSpec
