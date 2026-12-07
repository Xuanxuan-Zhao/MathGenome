import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

open scoped TensorProduct

universe u v

namespace SchemeFoundations.SmoothCenterAssociatedGraded.Specs

/-- The quotient of the Rees algebra of the extended coordinate ideal by the
center is the symmetric algebra via the canonical degree-one map. -/
def affineSymmetricReesStatement : Prop :=
  ∀ {k : Type u} [Field k] {d : ℕ} {R : Type v} [CommRing R]
    [Algebra (MvPolynomial (Fin d) k) R] [Module.Flat (MvPolynomial (Fin d) k) R]
    (S : Finset (Fin d)),
    let P := MvPolynomial (Fin d) k
    let J₀ : Ideal P := Ideal.span (MvPolynomial.X '' (S : Set (Fin d)))
    let J := J₀.map (algebraMap P R)
    let D := (R ⧸ J) ⊗[R] reesAlgebra J
    ∃ (b : Module.Basis S (R ⧸ J) J.Cotangent) (f : J.Cotangent →ₗ[R ⧸ J] D),
      (∀ j : S, b j =
        J.toCotangent ⟨algebraMap P R (MvPolynomial.X j.1),
          Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j.1, j.2, rfl⟩)⟩) ∧
      (∀ a : J, f (J.toCotangent a) =
        (1 : R ⧸ J) ⊗ₜ[R] (⟨Polynomial.monomial 1 a.1,
          reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact a.2)⟩ : reesAlgebra J)) ∧
      IsSymmetricAlgebra f

end SchemeFoundations.SmoothCenterAssociatedGraded.Specs
