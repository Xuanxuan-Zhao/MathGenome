import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

namespace Specs.SchemeFoundations.SmoothTransverseSurfaceQuotients

universe u v

/-- A parameter of a regular local ring cuts out a regular local ring of
dimension one less. -/
def regularQuotientOfParameter : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (s : R)
    (_ : s ∈ IsLocalRing.maximalIdeal R)
    (_ : s ∉ IsLocalRing.maximalIdeal R ^ 2) (d : ℕ)
    (_ : ringKrullDim R = (d : WithBot ℕ∞)),
    IsRegularLocalRing (R ⧸ Ideal.span {s}) ∧
      ringKrullDim (R ⧸ Ideal.span {s}) = ((d - 1 : ℕ) : WithBot ℕ∞)

/-- An arbitrary affine cover may be used to test transversality of the
equations of an ideal sheaf on a smooth integral surface. -/
def smoothTransverseQuotient : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of k)) [Smooth f]
    (I : X.IdealSheafData) [Nonempty I.subscheme]
    (ι : Type v) (U : ι → X.affineOpens)
    (_ : (⨆ j, (U j).1) = ⊤),
    (∀ j, Nonempty (U j).1 →
      let A := Γ(X, (U j).1)
      ∃ (alg : Algebra k A), letI := alg
        Algebra.FiniteType k A ∧ ringKrullDim A = 2 ∧
        ∃ s : A, I.ideal (U j) = Ideal.span {s} ∧
          ∀ ψ : A →ₐ[k] k, ψ s = 0 →
            letI : Algebra A k := ψ.toRingHom.toAlgebra
            (1 : k) ⊗ₜ[A] KaehlerDifferential.D k A s ≠ 0) →
    Smooth (I.subschemeι ≫ f) ∧ topologicalKrullDim I.subscheme = 1

end Specs.SchemeFoundations.SmoothTransverseSurfaceQuotients
