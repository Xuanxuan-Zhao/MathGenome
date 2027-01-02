import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Connectivity
import Mathlib.Data.ZMod.Basic

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesMooreDetection
open TriangleSpec ConnectivitySpec

def detection : Prop :=
  ∀ P : Preadditive H.{0}, letI := P
    (∀ e : H.{0} ≌ H.{0}, e.functor.Additive) →
    ∀ (p : ℕ), p.Prime → ∀ R : ConvenientSpectrum.{0}, R.obj = sphereSpectrum →
    ∀ (l : ℤ) (Y Z : H.{0}),
      Nonempty ((sphere R l ⟶ Y) ≃+ ZMod p) →
      Nonempty ((sphere R (l+1) ⟶ Z) ≃+ ZMod p) →
      (∀ j : ℤ, j ≠ l → Subsingleton (sphere R j ⟶ Y)) →
      (∀ j : ℤ, j ≠ l+1 → Subsingleton (sphere R j ⟶ Z)) →
      ∃ (B C : ConvenientSpectrum.{0}) (q : B ⟶ C) (_ : L.obj C ≅ Y)
        (r : L.obj (convenientMappingCofiber q) ⟶ Z),
        Nonempty ((sphere R l ⟶ L.obj B) ≃+ ZMod (p^2)) ∧
        Function.Surjective (fun a : sphere R l ⟶ L.obj B => a ≫ L.map q) ∧
        Function.Injective (fun a : sphere R (l+1) ⟶ L.obj (convenientMappingCofiber q) => a ≫ r)

end IndexGeometry.TOP05.JamesPowerOperations.JamesMooreDetection
