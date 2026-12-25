import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace JointGeometry.FormalCoordinates

open IsLocalRing

abbrev PolynomialRing (d : ℕ) := MvPolynomial (Fin d) ℝ

/-- The ideal of the origin, given by vanishing of the constant term. -/
noncomputable abbrev originIdeal (d : ℕ) : Ideal (PolynomialRing d) :=
  RingHom.ker MvPolynomial.constantCoeff

instance (d : ℕ) : (originIdeal d).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨MvPolynomial.C r, MvPolynomial.constantCoeff_C _ r⟩

abbrev OriginLocalRing (d : ℕ) := Localization.AtPrime (originIdeal d)

abbrev CompletedOriginRing (d : ℕ) :=
  AdicCompletion (maximalIdeal (OriginLocalRing d)) (OriginLocalRing d)

abbrev SeriesRing (d : ℕ) := MvPowerSeries (Fin d) ℝ

namespace Specs

/-- The completion isomorphism carries each series to its total-degree jets
and sends polynomial coordinates to the corresponding completed local coordinates. -/
def completionAtOriginType : Prop :=
  ∀ d : ℕ, ∃ e : SeriesRing d ≃ₐ[ℝ] CompletedOriginRing d,
    (∀ (f : SeriesRing d) (n : ℕ),
      AdicCompletion.evalₐ (maximalIdeal (OriginLocalRing d)) n (e f) =
        Ideal.Quotient.mk _
          (algebraMap (PolynomialRing d) (OriginLocalRing d) (MvPowerSeries.truncTotal n f))) ∧
    (∀ i : Fin d, e (MvPowerSeries.X i) =
      algebraMap (OriginLocalRing d) (CompletedOriginRing d)
        (algebraMap (PolynomialRing d) (OriginLocalRing d) (MvPolynomial.X i)))

def regularSeriesType : Prop :=
  ∀ d : ℕ,
    ringKrullDim (SeriesRing d) = d ∧
    IsRegularLocalRing (SeriesRing d) ∧
    maximalIdeal (SeriesRing d) = Ideal.span (Set.range (MvPowerSeries.X (R := ℝ) (σ := Fin d)))

def integrallyClosedSeriesType : Prop :=
  ∀ d : ℕ, IsIntegrallyClosed (SeriesRing d)

end Specs
end JointGeometry.FormalCoordinates
