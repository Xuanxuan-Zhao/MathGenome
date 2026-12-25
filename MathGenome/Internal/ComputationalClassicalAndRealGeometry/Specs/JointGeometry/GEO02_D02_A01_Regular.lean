import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Translation

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Regular

attribute [local instance] Classical.decEq

variable {k : Type u} [Field k]

/-- The product of two copies of the projective cubic over the given field. -/
abbrev Square (E : Data k) := pullback (structureMap E) (structureMap E)

/-- A morphism on the projective cubic product, over the base, inducing
the given pointwise operation over every extension field. -/
def Realizes (E : Data k)
    (op : ∀ (L : Type u) [Field L] [Algebra k L], Point E L → Point E L → Point E L)
    (f : Square E ⟶ scheme E) : Prop :=
  f ≫ structureMap E = pullback.fst _ _ ≫ structureMap E ∧
    ∀ (L : Type u) [Field L] [Algebra k L] (P Q : Point E L)
      (a : Spec (.of L) ⟶ Square E),
      a ≫ pullback.fst _ _ = specPoint P →
      a ≫ pullback.snd _ _ = specPoint Q →
      a ≫ f = specPoint (op L P Q)

/-- Chord-and-tangent addition is regular, including on function-field points. -/
def Addition : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k), ∃ f, Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) f

/-- Chord-and-tangent subtraction is regular on the entire product. -/
def Subtraction : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k), ∃ f, Realizes E (fun L [Field L] [Algebra k L] P Q => P - Q) f

/-- Pointwise sum and negative of additive endomorphisms are endomorphisms. -/
def AdditiveOperations : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) (a b : Endomorphism E),
      (∃ c : Endomorphism E, ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
        c.mapPoint L P = a.mapPoint L P + b.mapPoint L P) ∧
      (∃ c : Endomorphism E, ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
        c.mapPoint L P = -a.mapPoint L P)

/-- Composition has the composite scheme morphism and the composite action. -/
def Composition : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) (a b : Endomorphism E),
      ∃ c : Endomorphism E, c.hom = a.hom ≫ b.hom ∧
        ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
          c.mapPoint L P = b.mapPoint L (a.mapPoint L P)

/-- Multiplication by any integer is an additive endomorphism of the curve. -/
def IntegerMultiplication : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) (n : ℤ),
      ∃ c : Endomorphism E, ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
        c.mapPoint L P = n • P

end Specs.JointGeometry.ShortWeierstrass.Regular
