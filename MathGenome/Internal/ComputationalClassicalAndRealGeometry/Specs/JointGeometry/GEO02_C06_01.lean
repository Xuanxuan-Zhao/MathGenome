import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_01_Effective

namespace Specs.JointGeometry.GEO02_C06_01

open Polynomial
open Specs.JointGeometry.GEO02_IndexDefs
open Specs.GEO02.EffectiveIndex

/-- The index on the open extended interval is the difference of the inner
one-sided variations of the signed remainder sequence. -/
def CauchyIndexFormula : Prop :=
  ∀ (A B : ℝ[X]) (a b : EReal), B ≠ 0 → a < b →
    cauchyIndex A B a b =
      oneSidedVariation (signedRemainders A B) true a -
      oneSidedVariation (signedRemainders A B) false b

/-- The finite endpoint signs are determined by the first nonzero Taylor term. -/
def FiniteSigns : Prop := Specs.JointGeometry.GEO02_C06_01_Sides.FiniteSigns

/-- The signs at infinite endpoints are determined by the leading term. -/
def InfiniteSigns : Prop := Specs.JointGeometry.GEO02_C06_01_Sides.InfiniteSigns

/-- Over an effective ordered subfield the signed remainder and endpoint sign
algorithms compute the index using polynomial and endpoint codes. -/
def EffectiveIndexFormula : Prop :=
  ∀ (K : Subfield ℝ) (E : JointGeometry.EffectiveField K)
    (O : JointGeometry.EffectiveOrder E.toEffectiveRing)
    (order : JointGeometry.StorageOrder 1) (A B : CodedPolynomial E) (a b : Endpoint E),
    Valid E order A → Valid E order B → polynomial E B ≠ 0 →
    realEndpoint E a < realEndpoint E b →
    cauchyIndex (realPolynomial E A) (realPolynomial E B) (realEndpoint E a) (realEndpoint E b) =
      variation E O order true a (chain E order A B) -
      variation E O order false b (chain E order A B)

end Specs.JointGeometry.GEO02_C06_01
