import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineSets
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Reduced tensor products and the affine part of CMP03. -/

open scoped TensorProduct
open MvPolynomial
open Specs.SchemeFoundations.ClassicalAffineSets AlgebraicSet

noncomputable section

namespace Specs.SchemeFoundations.ReducedAffineProducts

universe u v w

variable {k : Type u} [Field k] {m n : ℕ}

/-- The equations of the factors, extended to the two blocks of ambient variables. -/
def joinedIdeal (I : Ideal (MvPolynomial (Fin m) k))
    (J : Ideal (MvPolynomial (Fin n) k)) : Ideal (MvPolynomial (Fin (m + n)) k) :=
  I.map (rename (Fin.castAdd n)) ⊔ J.map (rename (Fin.natAdd m))

/-- The algebraic product in the concatenated ambient space, with the induced
Zariski topology and the usual notion of regular functions on an algebraic set. -/
def affineProduct (Z : AlgebraicSet k m) (W : AlgebraicSet k n) : AlgebraicSet k (m + n) :=
  AlgebraicSet.ofIdeal (joinedIdeal (vanishingIdeal k Z.carrier) (vanishingIdeal k W.carrier))

/-- Evaluation on a pair of (k)-valued points, extended to the tensor product. -/
def tensorEvaluation {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] :
    A ⊗[k] B →ₐ[k] (((A →ₐ[k] k) × (B →ₐ[k] k)) → k) :=
  AlgHom.pi fun x => Algebra.TensorProduct.lift x.1 x.2 fun _ _ => Commute.all _ _

/-- Evaluation at all pairs is faithful and the tensor algebra is reduced.
The hypotheses and conclusion allow zero rings. -/
def ReducedTensor : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (A : Type v) (B : Type w)
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [IsReduced A] [IsReduced B] [Algebra.FiniteType k A] [Algebra.FiniteType k B],
    Function.Injective (tensorEvaluation (k := k) (A := A) (B := B)) ∧
      IsReduced (A ⊗[k] B) ∧ (Subsingleton A ∨ Subsingleton B → Subsingleton (A ⊗[k] B))

/-- For any two polynomial presentations, the joined ideal is radical and its
zero set consists of all pairs of factor points. The quotient isomorphism
sends the two blocks to the canonical tensor inclusions. -/
def ProductPresentation : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {A : Type v} {B : Type w}
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [IsReduced A] [IsReduced B]
    {m n : ℕ} (φ : MvPolynomial (Fin m) k →ₐ[k] A) (ψ : MvPolynomial (Fin n) k →ₐ[k] B),
    Function.Surjective φ → Function.Surjective ψ →
    let I := RingHom.ker φ
    let J := RingHom.ker ψ
    let L := joinedIdeal I J
    L.IsRadical ∧
    (∀ z : Point k (m + n), z ∈ zeroLocus k L ↔
        (z ∘ Fin.castAdd n) ∈ zeroLocus k I ∧ (z ∘ Fin.natAdd m) ∈ zeroLocus k J) ∧
    vanishingIdeal k (zeroLocus k L) = L ∧
    ∃ e : (MvPolynomial (Fin (m + n)) k ⧸ L) ≃ₐ[k] (A ⊗[k] B),
      ∀ (p : MvPolynomial (Fin m) k) (q : MvPolynomial (Fin n) k),
        e (Ideal.Quotient.mk L (rename (Fin.castAdd n) p * rename (Fin.natAdd m) q)) =
          φ p ⊗ₜ[k] ψ q

/-- The points of the actual embedded affine product are the concatenated
tuples. Its regular projections and coordinate algebra agree with the two
tensor inclusions and evaluation on pairs. -/
def ClassicalProduct : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {m n : ℕ}
    (Z : AlgebraicSet k m) (W : AlgebraicSet k n),
    let P := affineProduct Z W
    ∃ (pair : Z.Points × W.Points ≃ P.Points)
      (πZ : RegularMap P Z) (πW : RegularMap P W)
      (e : (Z.CoordinateRing ⊗[k] W.CoordinateRing) ≃ₐ[k] P.CoordinateRing),
      (∀ x y, (pair (x, y)).val = Fin.append x.val y.val) ∧
      (∀ z : P.Points, (πZ z).val = z.val ∘ Fin.castAdd n ∧ (πW z).val = z.val ∘ Fin.natAdd m) ∧
      (∀ z a b, AlgebraicSet.eval z (e (a ⊗ₜ[k] b)) =
        AlgebraicSet.eval (πZ z) a * AlgebraicSet.eval (πW z) b) ∧
      (∀ p : MvPolynomial (Fin m) k,
        e (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := W.CoordinateRing) (Ideal.Quotient.mk _ p)) =
          Ideal.Quotient.mk _ (rename (Fin.castAdd n) p)) ∧
      (∀ q : MvPolynomial (Fin n) k,
        e (Algebra.TensorProduct.includeRight (R := k) (A := Z.CoordinateRing) (B := W.CoordinateRing) (Ideal.Quotient.mk _ q)) =
          Ideal.Quotient.mk _ (rename (Fin.natAdd m) q))

end Specs.SchemeFoundations.ReducedAffineProducts
