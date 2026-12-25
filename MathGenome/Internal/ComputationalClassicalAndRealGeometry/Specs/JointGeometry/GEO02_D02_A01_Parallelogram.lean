import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Degree
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Heights
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Regular
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeNormalization

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Parallelogram
attribute [local instance] Classical.decEq

open Heights (FunctionField FunctionFieldPoint height)
open Specs.SchemeFoundations.IntegralSchemeNormalization (genericPointMorphism)

/-- The x-coordinate height of the generic image equals twice the curve degree. -/
def GenericImageHeight : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)]
    [IsLocallyNoetherian (scheme E)] (a : Endomorphism E) (η : FunctionFieldPoint E),
    letI := (Heights.constantMap E).toAlgebra
    specPoint η = genericPointMorphism (scheme E) →
      height E (a.mapPoint (FunctionField E) η).xRep = 2 * (degree a : ℤ)

/-- The degree identity for the pointwise sum and difference of endomorphisms. -/
def DegreeParallelogram : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) [IsIntegral (scheme E)] (a b s d : Endomorphism E),
      (∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
        s.mapPoint L P = a.mapPoint L P + b.mapPoint L P) →
      (∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
        d.mapPoint L P = a.mapPoint L P - b.mapPoint L P) →
      degree s + degree d = 2 * degree a + 2 * degree b

end Specs.JointGeometry.ShortWeierstrass.Parallelogram
