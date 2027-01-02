import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealFour

noncomputable section
namespace IndexGeometry.TOP05.RealProjectiveK
open JointGeometry.Spectra.Specs P202Specs.RealProjectiveHomology P202Specs.RealProjectiveRing
open JointTopology.Bundles BundleKSpec Products

abbrev RP := Space 4
abbrev Red := reducedKU 0 (based RP (coordinatePoint 4))
abbrev inc : C(Space 3, RP) := (standardInclusion 3 4 (by decide)).hom

def L (T : ProjectiveK.UniversalLine) (h : T.rank = 1)
    (f : C(RP,LineSpaces.Infinite ℂ)) := (ProjectiveK.plane T h).pullback f

def result : Prop :=
  ∃ (c : CompactSpace RP) (s : T2Space RP) (d : CompactSpace (Space 3)) (r : T2Space (Space 3)),
    letI := c
    letI := s
    letI := d
    letI := r
    Subsingleton (reducedKU 1 (RelativeSequence.pointed RP)) ∧
    ∃ (t : Binary.{0}) (p : K0 RP →+ K0 (Space 3))
      (T : ProjectiveK.UniversalLine) (h : T.rank = 1) (f : C(RP,LineSpaces.Infinite ℂ)),
      TensorRing t ∧ BundleGroup.Pulls inc p ∧ LineClass.Taut T ∧ RealFourSpec.ComplexSpan f ∧
      let u := ofBundle (L T h f) - line RP
      ∃ e : ZMod 4 ≃+ Red, (e 1).val = u ∧
        t RP u u = (-2 : ℤ) • u ∧ t RP u u ≠ 0 ∧
        ∀ y, p y = 0 ↔ y = 0 ∨ y = t RP u u

end IndexGeometry.TOP05.RealProjectiveK
