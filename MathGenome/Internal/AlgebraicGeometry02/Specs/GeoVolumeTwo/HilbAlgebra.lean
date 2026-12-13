import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
open MvPolynomial TensorProduct
universe u
namespace GeoVolumeTwo.HilbAlgebra
abbrev Exp (r : ℕ) := Fin r →₀ ℕ
abbrev Poly (R : Type u) [CommRing R] (r : ℕ) := MvPolynomial (Fin r) R
variable {r d s : ℕ}
def word (R : Type u) [CommRing R] (m : Exp r) : Poly R r := monomial m 1
def Short (w : Fin d → Exp r) : Prop := ∀ i, (w i).degree ≤ d - 1

variable {k R : Type u} [Field k] [CommRing R]
def images (I : Ideal (Poly R r)) (w : Fin d → Exp r) (i : Fin d) :=
  Ideal.Quotient.mk I (word R (w i))

def Based (I : Ideal (Poly R r)) (w : Fin d → Exp r) : Prop :=
  ∃ b : Module.Basis (Fin d) R (Poly R r ⧸ I), ∀ i, b i = images I w i

def Satisfies [Algebra k R] (f : Fin s → Poly k r) (I : Ideal (Poly R r)) : Prop :=
  ∀ j, MvPolynomial.map (algebraMap k R) (f j) ∈ I

/-- The basis condition on the pullback of the quotient module. -/
def BasisAfter (I : Ideal (Poly R r)) (w : Fin d → Exp r)
    (S : Type u) [CommRing S] [Algebra R S] : Prop :=
  ∃ b : Module.Basis (Fin d) S (S ⊗[R] (Poly R r ⧸ I)),
    ∀ i, b i = 1 ⊗ₜ[R] images I w i

/-- Coordinates for every word. The entries for zero, singletons and sums of
two basis words are the unit, generators and multiplication table. -/
abbrev Coord (r d : ℕ) := Exp r × Fin d
def reduceWord (c : Coord r d → R) (i : Fin d) : Poly R r →ₗ[R] R :=
  (basisMonomials (Fin r) R).constr R (fun m => c (m,i))

/-- Reduction commutes with multiplication by every word. Thus multiplication
descends from the polynomial ring, imposing all unital commutative algebra laws. -/
def Equations [Algebra k R] (f : Fin s → Poly k r) (w : Fin d → Exp r)
    (c : Coord r d → R) : Prop :=
  (∀ j i, c (w j,i) = if j = i then 1 else 0) ∧
  (∀ m n i, c (m+n,i) = ∑ j, c (m,j) * c (w j+n,i)) ∧
  (∀ j i, reduceWord c i (MvPolynomial.map (algebraMap k R) (f j)) = 0)

def parameters (w : Fin d → Exp r) : Set (Coord r d) :=
  {p | p.1 = 0 ∨ (∃ a, p.1 = Finsupp.single a 1) ∨ ∃ i j, p.1 = w i + w j}

end GeoVolumeTwo.HilbAlgebra

namespace Specs.GeoVolumeTwo.HilbAlgebra
open _root_.GeoVolumeTwo.HilbAlgebra

def cover : Prop := ∀ {r d : ℕ}, 0 < d → ∀ (R : Type u) [CommRing R]
    (I : Ideal (Poly R r)), Module.Finite R (Poly R r ⧸ I) →
    Module.Projective R (Poly R r ⧸ I) →
    (∀ p : PrimeSpectrum R, Module.rankAtStalk (Poly R r ⧸ I) p = d) →
    ∃ U : (Fin d → Exp r) → Set (PrimeSpectrum R),
      (∀ w, IsOpen (U w)) ∧ (∀ p, ∃ w, Short w ∧ p ∈ U w) ∧
      ∀ w (S : Type u) [CommRing S] [Algebra R S],
        BasisAfter I w S ↔ Set.range (PrimeSpectrum.comap (algebraMap R S)) ⊆ U w

/-- Spec A with universal ideal J. Homomorphisms specialize all coordinates,
and extension of J is the universal closed family on affine tests. -/
def chart : Prop := ∀ {r s d : ℕ} (k : Type u) [Field k] (f : Fin s → Poly k r)
    (w : Fin d → Exp r), ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A)
    (x : Coord r d → A) (J : Ideal (Poly A r)),
    Algebra.FiniteType k A ∧ Algebra.adjoin k (x '' parameters w) = ⊤ ∧
    Equations f w x ∧ Satisfies f J ∧ Based J w ∧
    (∀ (R : Type u) [CommRing R] [Algebra k R] (c : Coord r d → R),
      Equations f w c ↔ ∃! φ : A →ₐ[k] R, ∀ a, φ (x a) = c a) ∧
    (∀ (R : Type u) [CommRing R] [Algebra k R] (φ : A →ₐ[k] R) (p : Poly R r),
      p ∈ J.map (MvPolynomial.map φ.toRingHom) ↔
        ∀ i, reduceWord (φ ∘ x) i p = 0) ∧
    ∀ (R : Type u) [CommRing R] [Algebra k R] (I : Ideal (Poly R r)),
      Satisfies f I ∧ Based I w ↔ ∃! φ : A →ₐ[k] R, J.map (MvPolynomial.map φ.toRingHom) = I
end Specs.GeoVolumeTwo.HilbAlgebra
