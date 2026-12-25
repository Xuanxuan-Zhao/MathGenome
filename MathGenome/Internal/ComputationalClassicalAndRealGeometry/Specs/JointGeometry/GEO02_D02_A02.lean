import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Frobenius
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Torsion
import Mathlib.Analysis.Real.Sqrt

noncomputable section

universe u

namespace Specs.JointGeometry.ShortWeierstrass

open CurveDegree (compEndomorphism idEndomorphism)
open Frobenius (geometric IsCoordinateFrobenius)
open PrimeTorsion (torsionModule)

attribute [local instance] Classical.decEq

/-- The Hasse bound and the Frobenius equation on the geometric cubic,
together with the structure of its prime-to-characteristic torsion. -/
def FrobeniusHasseTorsion : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ E : Data k,
      let K := AlgebraicClosure k
      let W := geometric E
      let q : ℤ := Fintype.card k
      let t : ℤ := q + 1 - Nat.card (Point E k)
      (∃ π : Endomorphism W, IsCoordinateFrobenius π ∧
        ∃ G : AddCommGroup (Endomorphism W),
          letI := G
          (0 : Endomorphism W).hom = zeroMorphism W ∧
          (∀ (a b : Endomorphism W) (L : Type u) [Field L] [Algebra K L]
            (P : Point W L), (a + b).mapPoint L P = a.mapPoint L P + b.mapPoint L P) ∧
          (∀ (n : ℤ) (a : Endomorphism W) (L : Type u) [Field L] [Algebra K L]
            (P : Point W L), (n • a).mapPoint L P = n • a.mapPoint L P) ∧
          |(t : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) ∧
          compEndomorphism π π - t • π + q • idEndomorphism W = 0) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ ringChar k →
        letI := torsionModule E ℓ
        Nonempty (torsion E ℓ ≃ₗ[ZMod ℓ] (Fin 2 → ZMod ℓ)))

end Specs.JointGeometry.ShortWeierstrass
