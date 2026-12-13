import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgSquareZero
import Mathlib.RingTheory.Kaehler.Basic

open CategoryTheory DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DgSquareZero
open Specs.DerivedFormalization.Affine.CotangentComplex (Model)
open Specs.DerivedFormalization.Affine.SquareZeroMaps
open Specs.DerivedFormalization.Affine.SquareZeroHomotopy
open Specs.DerivedFormalization.Affine.Tensor (act term)

universe u v

namespace Specs.GeoVolumeTwo.DAG05
noncomputable section

def general : Prop := tangent.{u,v} ∧ resolutionChange.{u,v}

variable (k : Type u) [Field k] [CharZero k]
variable (A B : Type v) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

abbrev disc (S : Type v) [CommRing S] [Algebra k S] :=
  NonpositiveCDGA.ordinary (CommAlgCat.of k S)

abbrev arrow : disc k A ⟶ disc k B :=
  NonpositiveCDGA.ordinaryMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B))

variable {k A B}

abbrev aug (R : Model (arrow k A B)) : R.algebra.complex.X 0 →ₗ[k] B :=
  (R.augmentation.chainMap.f 0).hom

abbrev L (R : Model (arrow k A B)) := R.module (signedTensor k)

/-- The B-action on degree zero, in left module notation. -/
abbrev termModule (X : (disc k B).Module) : Module B (term X 0) where
  smul b x := act X 0 0 0 rfl x b
  one_smul x := X.act_id () 0 x
  mul_smul a b x := by
    rw [mul_comm]
    exact (X.act_assoc (a := ()) (b := ()) (c := ()) 0 0 0 x b a).symm
  smul_zero b := by change act X 0 0 0 rfl 0 b = 0; rw [map_zero]; rfl
  smul_add b x y := by change act X 0 0 0 rfl (x+y) b = _; rw [map_add]; rfl
  add_smul a b x := map_add (act X 0 0 0 rfl x) a b
  zero_smul x := map_zero (act X 0 0 0 rfl x)

/-- Explicit cokernel presentation of H⁰, including the universal symbol. -/
def kahler : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A B : Type v) [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (R : Model (arrow k A B)),
    letI := termModule (L R)
    IsNonpositive (L R) ∧
    ∃ p : term (L R) 0 →ₗ[B] Ω[B⁄A], Function.Surjective p ∧
      (∀ x, p x = 0 ↔ ∃ y, ((L R).complex ()).d (-1) 0 y = x) ∧
      (∀ x, p (symbol R (signedTensor k) 0 x) = KaehlerDifferential.D A B (aug R x)) ∧
      ∃ e : (term (L R) 0 ⧸ p.ker) ≃ₗ[B] Ω[B⁄A], ∀ x, e (p.ker.mkQ x) = p x

def ordinary : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A B : Type v) [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (R : Model (arrow k A B)) (M : Type v) [AddCommGroup M] [Module B M],
    letI := Module.compHom M (algebraMap A B)
    ∃ (N : (disc k B).Module) (_ : ∀ i : ℤ, i ≠ 0 → Subsingleton (term N i)),
      letI := termModule N
      ∃ (e : term N 0 ≃ₗ[B] M) (P : Paths N)
        (q : Quot (PolynomiallyHomotopic (R := R) P) ≃ Derivation A B M),
        ∀ (f : Lifts R N) x, q (Quot.mk _ f) (aug R x) =
          e (((splitExtension N).coord 0 (f.val.chainMap.f 0 x)).2)

end
end Specs.GeoVolumeTwo.DAG05
