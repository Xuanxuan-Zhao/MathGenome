import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Simple
import Mathlib.Algebra.Module.ZMod

noncomputable section

open AlgebraicGeometry
open scoped WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass.PrimeTorsion

variable {k : Type u} [Field k]
attribute [local instance] Classical.decEq

/-- The same short Weierstrass equation over the algebraic closure. -/
def geometricCurve (E : Data k) : Data (AlgebraicClosure k) where
  A := algebraMap k (AlgebraicClosure k) E.A
  B := algebraMap k (AlgebraicClosure k) E.B
  nonsingular := by
    have h : weierstrass (algebraMap k (AlgebraicClosure k) E.A)
        (algebraMap k (AlgebraicClosure k) E.B) =
        (weierstrass E.A E.B).map (algebraMap k (AlgebraicClosure k)) := by
      ext <;> simp [weierstrass]
    rw [h, WeierstrassCurve.map_Δ]
    simpa only [map_zero] using (algebraMap k (AlgebraicClosure k)).injective.ne E.nonsingular

/-- Scalar multiplication on the geometric torsion is induced by integer multiplication. -/
abbrev torsionModule (E : Data k) (ℓ : ℕ) : Module (ZMod ℓ) (torsion E ℓ) :=
  AddCommGroup.zmodModule fun P => Subtype.ext P.property

open Specs.JointGeometry.ShortWeierstrass.Cubic (originValue)
open Specs.JointGeometry.ShortWeierstrass.Differential (NonzeroDifferentialAt)
open SchemeFoundations.Specs.IntegralCurves (nonconstant)

def PrimeToCharacteristicTorsion : Prop :=
  ∀ {k : Type u} [Field k] [Finite k], 3 < ringChar k →
    ∀ (E : Data k) (ℓ : ℕ), ℓ.Prime → ℓ ≠ ringChar k →
      let C := geometricCurve E
      (∃ hI : IsIntegral (scheme C),
        letI := hI
        ∃ f : Endomorphism C,
          (∀ (L : Type u) [Field L] [Algebra (AlgebraicClosure k) L] (P : Point C L),
            f.mapPoint L P = ℓ • P) ∧
          NonzeroDifferentialAt f.hom (originValue C) ∧
          nonconstant f.hom ∧ IsFinite f.hom ∧ degree f = ℓ ^ 2 ∧
          (∀ x : scheme C, IsClosed ({f.hom x} : Set (scheme C)) →
            ∀ t : (scheme C).presheaf.stalk (f.hom x),
              Ideal.span {t} = IsLocalRing.maximalIdeal ((scheme C).presheaf.stalk (f.hom x)) →
              Ideal.span {f.hom.stalkMap x t} =
                IsLocalRing.maximalIdeal ((scheme C).presheaf.stalk x))) ∧
      Finite (torsion E ℓ) ∧ Nat.card (torsion E ℓ) = ℓ ^ 2 ∧
      letI := torsionModule E ℓ
      Module.finrank (ZMod ℓ) (torsion E ℓ) = 2 ∧
        Nonempty (torsion E ℓ ≃ₗ[ZMod ℓ] (Fin 2 → ZMod ℓ))

end Specs.JointGeometry.ShortWeierstrass.PrimeTorsion
