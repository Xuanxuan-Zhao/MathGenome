import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Frobenius
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open AlgebraicGeometry

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Frobenius

open CurveDegree (compEndomorphism idEndomorphism)
attribute [local instance] Classical.decEq

/-- The trace of coordinate Frobenius, its Hasse bound, and its equation
in the endomorphisms of the geometric cubic. -/
def TraceLaw : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} (π : Endomorphism (geometric E)), IsCoordinateFrobenius π →
      let W := geometric E
      let q : ℤ := Fintype.card k
      let t : ℤ := q + 1 - Nat.card (Point E k)
      ∃ hI : IsIntegral (scheme W),
        letI := hI
        ∃ G : AddCommGroup (Endomorphism W),
          letI := G
          (0 : Endomorphism W).hom = zeroMorphism W ∧
          (∀ (a b : Endomorphism W) (L : Type u) [Field L] [Algebra (AlgebraicClosure k) L]
            (P : Point W L), (a + b).mapPoint L P = a.mapPoint L P + b.mapPoint L P) ∧
          (∀ (n : ℤ) (a : Endomorphism W) (L : Type u) [Field L] [Algebra (AlgebraicClosure k) L]
            (P : Point W L), (n • a).mapPoint L P = n • a.mapPoint L P) ∧
          ∃ B : Endomorphism W →+ Endomorphism W →+ ℤ,
            (∀ a b, B a b = (degree (a + b) : ℤ) - degree a - degree b) ∧
            B (idEndomorphism W) π = t ∧
            (∀ m n : ℤ, (degree (m • idEndomorphism W - n • π) : ℤ) =
              m ^ 2 - t * m * n + q * n ^ 2) ∧
            |(t : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) ∧
            B (idEndomorphism W) (compEndomorphism π π) = t ^ 2 - 2 * q ∧
            degree (compEndomorphism π π - t • π + q • idEndomorphism W) = 0 ∧
            compEndomorphism π π - t • π + q • idEndomorphism W = 0

end Specs.JointGeometry.ShortWeierstrass.Frobenius
