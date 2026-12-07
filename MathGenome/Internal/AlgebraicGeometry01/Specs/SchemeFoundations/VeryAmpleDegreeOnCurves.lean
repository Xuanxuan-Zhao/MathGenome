import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CurveRiemannRoch
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RepresentableProjectivePoints

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.VeryAmpleDegreeOnCurves

open SmoothProjectiveDuality (HSheaf)
open TraceDualityForLineBundles (IsProjectiveOver)
open CurveRiemannRoch (cartierDegree genus h0)
open RelativeDifferentialSheaf (relativeDifferentialForms)
open RelativeProjectiveSpace (StandardCharts projectiveSpace)
open RepresentableProjectivePoints (Tuple IsUniversal IsPulledBack)
open _root_.SchemeFoundations.DivisorSpecs (CartierDiv associatedModule)
open _root_.SchemeFoundations.LineBundleSpecs (LineBundle GloballyGenerated unit)

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The degree of a line bundle is its Euler characteristic minus that of the
structure sheaf. On the curve this is the weighted degree of any representing divisor. -/
def lineBundleDegree (p : X ⟶ Spec (CommRingCat.of k)) (L : LineBundle X) : ℤ :=
  (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank k (HSheaf p L.val i) : ℤ)) -
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank k (HSheaf p (unit X) i) : ℤ)

/-- A line bundle is very ample over the given field if it is the pullback
of the universal twisting line under a closed projective embedding. -/
def IsVeryAmple (p : X ⟶ Spec (CommRingCat.of k)) (L : LineBundle X) : Prop :=
  ∃ (n : ℕ) (C : StandardCharts (Spec (CommRingCat.of k)) n)
    (q : Tuple (projectiveSpace (Spec (CommRingCat.of k)) n).left n)
    (i : Over.mk p ⟶ projectiveSpace (Spec (CommRingCat.of k)) n),
    IsUniversal C q ∧ IsClosedImmersion i.left ∧
      Nonempty ((Scheme.Modules.pullback i.left).obj q.line.val ≅ L.val)

def CanonicalDegreeAndRiemannRoch : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p],
    IsProjectiveOver p → topologicalKrullDim X = 1 →
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    ∀ (K : CartierDiv X), Nonempty (associatedModule K ≅ relativeDifferentialForms p 1) →
      cartierDegree p K = 2 * (genus p : ℤ) - 2 ∧
      ∀ D : CartierDiv X,
        (h0 p D : ℤ) - (h0 p (K - D) : ℤ) = cartierDegree p D + 1 - (genus p : ℤ)

def GlobalGenerationDegree : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p],
    IsProjectiveOver p → topologicalKrullDim X = 1 →
    ∀ L : LineBundle X, 2 * (genus p : ℤ) ≤ lineBundleDegree p L → GloballyGenerated L.val

def VeryAmpleDegree : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p],
    IsProjectiveOver p → topologicalKrullDim X = 1 →
    ∀ L : LineBundle X, 2 * (genus p : ℤ) + 1 ≤ lineBundleDegree p L → IsVeryAmple p L

end

end Specs.SchemeFoundations.VeryAmpleDegreeOnCurves
