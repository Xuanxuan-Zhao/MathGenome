import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Degree

noncomputable section

open AlgebraicGeometry
open scoped WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass.DegreeForm

open CurveDegree (compEndomorphism idEndomorphism)
attribute [local instance] Classical.decEq

/-- The degree form on the endomorphisms of the nonsingular short Weierstrass
cubic. The additive group is characterized by the chord-and-tangent action
over every extension field. The two additive homomorphism structures on the
polar form express bilinearity over the integers. -/
def DegreeLaws : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k), ∃ hI : IsIntegral (scheme E),
      letI := hI
      ∃ G : AddCommGroup (Endomorphism E),
        letI := G
        (0 : Endomorphism E).hom = zeroMorphism E ∧
        (∀ (a b : Endomorphism E) (L : Type u) [Field L] [Algebra k L] (P : Point E L),
          (a + b).mapPoint L P = a.mapPoint L P + b.mapPoint L P) ∧
        (∀ (n : ℤ) (a : Endomorphism E) (L : Type u) [Field L] [Algebra k L] (P : Point E L),
          (n • a).mapPoint L P = n • a.mapPoint L P) ∧
        degree (0 : Endomorphism E) = 0 ∧
        (∀ a : Endomorphism E, a ≠ 0 → 0 < degree a) ∧
        (∀ a b : Endomorphism E, degree (compEndomorphism a b) = degree a * degree b) ∧
        (∀ a b : Endomorphism E, degree (a + b) + degree (a - b) = 2 * degree a + 2 * degree b) ∧
        (∃ B : Endomorphism E →+ Endomorphism E →+ ℤ,
          (∀ a b, B a b = (degree (a + b) : ℤ) - degree a - degree b) ∧
          (∀ a b, B a b = B b a)) ∧
        (∀ n : ℤ, (degree (n • idEndomorphism E) : ℤ) = n ^ 2)

end Specs.JointGeometry.ShortWeierstrass.DegreeForm
