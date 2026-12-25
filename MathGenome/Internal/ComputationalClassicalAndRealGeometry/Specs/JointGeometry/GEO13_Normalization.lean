import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealAffine
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic

namespace Specs.JointGeometry.RealAffine

universe u

/-- The integral closure in the fraction field is a finite module over the affine domain. -/
def normalization_finiteType : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra ℝ A] [Algebra.FiniteType ℝ A],
    Module.Finite A (normalization A)

/-- A finite real polynomial presentation, with the presentation map onto the actual
normalization. -/
def normalization_presentationType : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra ℝ A] [Algebra.FiniteType ℝ A],
    ∃ (n : ℕ) (π : Poly n →ₐ[ℝ] normalization A),
      Function.Surjective π ∧ (RingHom.ker π.toRingHom).FG

/-- Real algebra maps on the normalization are exactly the real solutions of the relations.
In these coordinates the value of any element of the normalization is computed by
evaluating a polynomial representative. -/
def normalization_presentation_pointsType : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra ℝ A]
    {n : ℕ} (π : Poly n →ₐ[ℝ] normalization A), Function.Surjective π →
    ∃ e : realPoints (normalization A) ≃ zeroLocus (RingHom.ker π.toRingHom : Set (Poly n)),
      ∀ (φ : realPoints (normalization A)) (p : Poly n),
        MvPolynomial.eval (e φ).val p = φ (π p)

/-- Integral normalization preserves the Krull dimension of the affine domain. -/
def normalization_dimensionType : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra ℝ A],
    ringKrullDim (normalization A) = ringKrullDim A

/-- The normalization map becomes an isomorphism after inverting one nonzero element
of the base. On the same principal open its projection on real points is bijective. -/
def normalization_principalOpenType : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra ℝ A] [Algebra.FiniteType ℝ A],
    ∃ a : A, a ≠ 0 ∧
      Function.Bijective (Localization.awayMapₐ (normalizationMap A) a) ∧
      (∀ φ : realPoints A, φ a ≠ 0 →
        ∃! ψ : realPoints (normalization A), normalizationProjection ψ = φ)

end Specs.JointGeometry.RealAffine
