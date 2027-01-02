import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesBonds
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperationsSpec
open TriangleSpec JamesSplittingSpec

abbrev T := JointGeometry.StableModels.stableShiftEquivalence.{0}

def U : ℕ → (CatSp ≌ CatSp)
  | 0 => CategoryTheory.Equivalence.refl
  | n+1 => (U n).trans T

def C (H : CatSp) : ℕ → CatSp
  | 0 => H
  | n+1 => T.functor.obj (C H n)

abbrev H {G : Type} [AddCommGroup G] (hG : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB G)) :=
  L.obj (OrthogonalSpec.restrict (EMSpec.HSp hG))

def result : Prop :=
  ∀ [a : Preadditive CatSp] (p : ℕ), p.Prime →
  ∀ (hG : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (ZMod p))),
  ∀ b : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ h : IsCGWH (power (p*(n+1)) 1),
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨power (p*(n+1)) 1,h⟩)
    let s := (n+1)*(p*2-2)
    ∀ x : W ⟶ (U s).functor.obj (H hG), x ≠ 0 →
      ∀ k : ℕ, 0 < k → k ≤ b →
        Function.Bijective (fun g : H hG ⟶ C (H hG) k => x ≫ (U s).functor.map g)

end IndexGeometry.TOP05.JamesPowerOperationsSpec
