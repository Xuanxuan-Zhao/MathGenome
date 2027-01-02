import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesSplitting

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesWeightsSpec
open TriangleSpec JamesSplittingSpec

abbrev spectrum (X : BasedSpace.{0}) (h : IsCGWH X) : CatSp :=
  L.obj (Sequential.suspensionSpectrumOf ⟨X,h⟩)

def result : Prop :=
  ∀ [Preadditive CatSp] (p m : ℕ), p.Prime → 1 ≤ m →
  let d := 2*m
  ∀ (h : ∀ n, IsCGWH (power n (d-1))) (l : IsCGWH (loopsPlus d)),
    (∃ a : ∀ n, spectrum (power n (d-1)) (h n) ⟶ spectrum (loopsPlus d) l,
      Nonempty (IsColimit (Cofan.mk _ a))) →
    ∀ W : CatSp, FromSpace p (loopsPlus d) W →
    ∀ E : ℕ → Spc, (∀ i, FromSpace p (power (p*i) (d-1)) (susp (i*(p*d-2)) (E i))) →
    ∃ a : ∀ t : ℕ × Bool,
      susp (t.1*(p*d-2) + if t.2 then d-1 else 0) (E t.1) ⟶ W,
      Nonempty (IsColimit (Cofan.mk W a))

end IndexGeometry.TOP05.JamesWeightsSpec
