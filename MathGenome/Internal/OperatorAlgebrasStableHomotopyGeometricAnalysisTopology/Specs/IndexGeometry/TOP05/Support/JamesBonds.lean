import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesSplitting

open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesBondsSpec
open TriangleSpec TelescopeSpec JamesSplittingSpec

def result : Prop :=
  ∀ [a : Preadditive CatSp] (p : ℕ), p.Prime →
  ∀ (S : Spc), S.obj = sphereSpectrum →
  ∀ (E : ℕ → Spc), (∀ i, Local p (L.obj (E i))) →
    (∀ i, FromSpace p (power (p*i) 1) (susp (i*(p*2-2)) (E i))) →
    LocalizationAt p (L.obj S) (L.obj (E 0)) →
    (∀ i, ConnectivitySpec.lower (E i) 0 ∧
      ∃ A : CatSp, CompactSpec.Cell A ∧ LocalizationAt p A (L.obj (E i))) →
    ∃ F : J.{0} ⥤ CatSp, (∀ i : ℕ, F.obj ⟨i⟩ = L.obj (E i)) ∧ Bottom p S F ∧
      ∀ j : ℤ, 0 < j → ∀ i (x : ConnectivitySpec.sphere S j ⟶ F.obj i),
        ∃ k, ∃ l : i ≤ k, x ≫ F.map (homOfLE l) = 0

end IndexGeometry.TOP05.JamesBondsSpec
