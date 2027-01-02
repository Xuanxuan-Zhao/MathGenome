import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LineClasses
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealProjective
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Bockstein
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section
open CategoryTheory P202Specs.SpheresDisks P202Specs.RealProjectiveHomology
open P202Specs.RealProjectiveRing P202Specs.CupProduct
open JointTopology.Bundles LineSpaces P202.Cellular
open Geo0702.Bockstein.Spec (Cochains doubling moduloTwo)
open Geo0702.Cohomology.Spec
namespace IndexGeometry.TOP05.RealFourSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev X := projective 4
abbrev F := ZMod 2

def integral : Prop :=
  Nonempty (H ℤ X 0 ≃+ ℤ) ∧ Nonempty (H ℤ X 2 ≃+ F) ∧
  Nonempty (H ℤ X 4 ≃+ F) ∧
  (∀ n : ℕ, n ≠ 0 → n ≠ 2 → n ≠ 4 → Subsingleton (H ℤ X n)) ∧
  ∀ n : ℤ, n < 0 → Subsingleton (Absolute ℤ X n)

/-- Classifying map of the complexification in homogeneous coordinates. -/
def ComplexSpan (f : C(Space 4, Infinite ℂ)) : Prop :=
  ∀ v : sphere 4, (f (quotientMap 4 v)).space =
    Submodule.span ℂ {Projective.pad (n := 4) (fun i => (v.val i : ℂ))}

def calculation : Prop :=
  ∃ (D : CoefficientMaps.{0,0} doubling) (R : CoefficientMaps.{0,0} moduloTwo)
    (h : D.absolute X ≫ R.absolute X = 0)
    (s : (ShortComplex.mk _ _ h).ShortExact)
    (f : C(Space 4, Infinite ℂ)) (x : H F X 1),
    ComplexSpan f ∧ RealProjectiveSpec.Detects (quotientMap 4) x ∧ x ≠ 0 ∧
    let δ := ((homologyAbIso F (Cochains F X) 1).inv ≫ s.δ 1 2 (by decide) ≫
      (homologyAbIso ℤ (Cochains ℤ X) 2).hom).hom
    let r := absoluteCoefficientMap moduloTwo R X
    Function.Injective (r 2) ∧
    (∀ y : H ℤ X 2, ∃ k : ℤ, k • δ x = y) ∧
    ∀ [CWStructure (Space 4)] {a : LineClass.H ℤ 2 (Infinite ℂ)}
      {c : LineClass.Classifier ℂ ℤ 2}, LineClass.Classifies a c →
      ∀ T : JointTopology.VBundle ℂ (Infinite ℂ), LineClass.Taut T → ∀ hT : T.rank = 1,
      let u := c (T.pullback f) hT
      u = δ x ∧ ∀ (A : NaturalCohomologyRing.{0,0} ℤ) (B : NaturalCohomologyRing.{0,0} F),
        r 2 u = cupPower (B.ring X) x 2 ∧
        r 4 ((A.ring X).product 2 2 u u) = cupPower (B.ring X) x 4 ∧
        cupPower (B.ring X) x 4 ≠ 0 ∧ (A.ring X).product 2 2 u u ≠ 0

end IndexGeometry.TOP05.RealFourSpec
