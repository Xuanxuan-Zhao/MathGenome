import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! R057-D07-204. Coordinate deletion and its boundary cases. -/
open MvPolynomial
universe u v
namespace NotesR057.D07.U204

noncomputable def eraseVariable (R : Type u) [CommRing R] {I : Type v} (i : I) :
    MvPolynomial I R →ₐ[R] MvPolynomial {j : I // j ≠ i} R :=
  killCompl Subtype.val_injective

namespace Specs

def CoordinateQuotients : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Type v) [Finite I] (i : I),
    let f := eraseVariable R i
    let K := Ideal.span ({X i} : Set (MvPolynomial I R))
    f (X i) = 0 ∧
    (∀ j (h : j ≠ i), f (X j) = X ⟨j,h⟩) ∧
    (∀ a : R, f (C a) = C a) ∧
    Function.Surjective f ∧
    RingHom.ker f = K ∧
    (∀ p, f p = 0 ↔ X i ∣ p) ∧
    ∃ e : (MvPolynomial I R ⧸ K) ≃ₐ[R] MvPolynomial {j : I // j ≠ i} R,
      ∀ p, e (Ideal.Quotient.mk K p) = f p

def OneVariable : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Type v) [Subsingleton I] (i : I),
    let K := Ideal.span ({X i} : Set (MvPolynomial I R))
    ∃ e : (MvPolynomial I R ⧸ K) ≃ₐ[R] R,
      e (Ideal.Quotient.mk K (X i)) = 0 ∧
      ∀ a : R, e (Ideal.Quotient.mk K (C a)) = a

def ZeroRing : Prop :=
  ∀ (R : Type u) [CommRing R] [Subsingleton R] (I : Type v) [Finite I] (i : I),
    let K := Ideal.span ({X i} : Set (MvPolynomial I R))
    Subsingleton (MvPolynomial I R) ∧ K = ⊤ ∧
    Subsingleton (MvPolynomial I R ⧸ K) ∧
    Subsingleton (MvPolynomial {j : I // j ≠ i} R)

def ThreeVariables : Prop :=
  ∀ (R : Type u) [CommRing R],
    let K := Ideal.span ({X 0} : Set (MvPolynomial (Fin 3) R))
    ∃ e : (MvPolynomial (Fin 3) R ⧸ K) ≃ₐ[R] MvPolynomial (Fin 2) R,
      e (Ideal.Quotient.mk K (X 0)) = 0 ∧
      (∀ j : Fin 2, e (Ideal.Quotient.mk K (X j.succ)) = X j) ∧
      ∀ a : R, e (Ideal.Quotient.mk K (C a)) = C a

end Specs
end NotesR057.D07.U204
