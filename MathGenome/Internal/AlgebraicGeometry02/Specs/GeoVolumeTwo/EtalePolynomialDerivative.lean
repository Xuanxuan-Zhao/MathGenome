import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace GeoVolumeTwo.EtalePolynomialDerivative

abbrev base := Spec (CommRingCat.of ℂ)
abbrev A (d : ℕ) : SchemeOverRing ℂ := Over.mk (AffineSpace (Fin d) base ↘ base)
abbrev E (d : ℕ) := Fin d → ℂ

def coords {d : ℕ} (t : FieldPoint (A d) ℂ) : E d := fun i =>
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (t.left.appTop (AffineSpace.coord base i))

end GeoVolumeTwo.EtalePolynomialDerivative

open GeoVolumeTwo GeoVolumeTwo.EtalePolynomialDerivative

def Specs.GeoVolumeTwo.EtalePolynomialDerivative.invertible : Prop :=
  ∀ {d : ℕ} {W : SchemeOverRing ℂ} (l : W ⟶ A d) (H : A d ⟶ A d),
    IsOpenImmersion l.left → Etale (l ≫ H).left → ∀ (w : FieldPoint W ℂ)
      (h : E d → E d), (∀ x, AnalyticAt ℂ h x) →
      (∀ t : FieldPoint (A d) ℂ, h (coords t) = coords (t ≫ H)) →
      ∃ e : E d ≃L[ℂ] E d, fderiv ℂ h (coords (w ≫ l)) = e.toContinuousLinearMap
