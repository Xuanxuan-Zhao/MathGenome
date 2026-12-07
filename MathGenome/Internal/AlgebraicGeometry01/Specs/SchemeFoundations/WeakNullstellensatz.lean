import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Maximal.Defs

/-! Independent statements for GEO-01-01, Theorem 1.1 (AFF01). -/

namespace Specs.SchemeFoundations.WeakNullstellensatz

universe u v

/-- Over any field, every maximal quotient of a finite-type algebra is finite. -/
def maximal_quotient_finite : Prop :=
  ∀ (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A),
    m.IsMaximal → Module.Finite k (A ⧸ m)

/-- Over an algebraically closed field the structure map identifies the field
with each maximal quotient. -/
def maximal_quotient_algebraMap_bijective : Prop :=
  ∀ (k : Type u) (A : Type v) [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A),
    m.IsMaximal → Function.Bijective (algebraMap k (A ⧸ m))

/-- The kernel bijection has inverse given by the quotient map followed by
the inverse of the residue field's structure map. -/
def algHom_maximalSpectrum : Prop :=
  ∀ (k : Type u) (A : Type v) [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A],
    ∃ e : (A →ₐ[k] k) ≃ MaximalSpectrum A,
      (∀ f, (e f).asIdeal = RingHom.ker f.toRingHom) ∧
      (∀ m, ∃ i : k ≃ₐ[k] A ⧸ m.asIdeal,
        (∀ c, i c = algebraMap k (A ⧸ m.asIdeal) c) ∧
        e.symm m = i.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m.asIdeal))

/-- In every finite dimension, the point corresponding to an evaluation
kernel is the unique tuple giving that kernel. -/
def point_maximalSpectrum : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ),
    ∃ e : (Fin n → k) ≃ MaximalSpectrum (MvPolynomial (Fin n) k),
      ∀ x, (e x).asIdeal = RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom

end Specs.SchemeFoundations.WeakNullstellensatz
