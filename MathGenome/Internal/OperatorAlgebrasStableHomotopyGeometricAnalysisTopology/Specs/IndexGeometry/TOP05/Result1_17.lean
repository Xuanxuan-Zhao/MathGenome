import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_16
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact

noncomputable section
open CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointTopology.Homotopy.HHopf
namespace IndexGeometry.TOP05.FirstStemSpec
open HopfSpec

abbrev levelTwo := sphereSpectrum.{0}.stage 2
abbrev stem := stablePi sphereSpectrum.{0} 1

def stabilize (a : HomotopyGroup.Pi 3 levelTwo levelTwo.point) : stem :=
  colimit.ι (stablePiDiagram sphereSpectrum 1) 1 (Additive.ofMul a)

def statement : Prop :=
  ∃ (p : C(S,L)) (_ : Projection p)
    (e : L ≃ₜ levelTwo) (h : e (p WhiteheadSpec.base) = levelTwo.point)
    (u : HomotopyGroup.Pi 3 S WhiteheadSpec.base),
    Function.Bijective (fun k : ℤ => u ^ k) ∧
    let j : BasedMap (target p WhiteheadSpec.base) levelTwo := ⟨⟨e,e.continuous⟩,h⟩
    let a := stabilize (piMap (j.comp (eta p WhiteheadSpec.base)) 1 u)
    a ≠ 0 ∧ a + a = 0 ∧ ∀ b : stem, b = 0 ∨ b = a

end IndexGeometry.TOP05.FirstStemSpec
