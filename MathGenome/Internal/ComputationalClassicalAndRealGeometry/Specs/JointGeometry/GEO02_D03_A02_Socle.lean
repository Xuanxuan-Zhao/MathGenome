import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace JointGeometry.GEO02_D03_A02_Socle.Specs

universe u v

/-- The usual graded Artinian complete intersection has a one-dimensional socle
and admits a homogeneous linear functional detecting every nonzero ideal. -/
def artinianCompleteIntersectionSocleType : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Finite σ]
    (forms : List (MvPolynomial σ K)),
    (∀ f ∈ forms, ∃ d : ℕ, 0 < d ∧ f.IsHomogeneous d) →
    RingTheory.Sequence.IsRegular (MvPolynomial σ K) forms →
    let I := Ideal.ofList forms
    let A := MvPolynomial σ K ⧸ I
    ∀ [IsArtinianRing A],
    let q := Ideal.Quotient.mk I
    let m := (RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := K))).map q
    Module.finrank K (m.annihilator.restrictScalars K) = 1 ∧
      ∃ (d : ℕ) (φ : A →ₗ[K] K),
        (∀ f : MvPolynomial σ K,
          φ (q (MvPolynomial.homogeneousComponent d f)) = φ (q f)) ∧
        ∀ J : Ideal A, J ≠ ⊥ → ∃ a ∈ J, φ a ≠ 0

end JointGeometry.GEO02_D03_A02_Socle.Specs
