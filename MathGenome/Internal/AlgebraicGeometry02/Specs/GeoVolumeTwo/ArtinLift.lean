import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MarkedDeformation
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Ideal.Quotient.Operations

open AlgebraicGeometry CategoryTheory
universe u
noncomputable section
namespace GeoVolumeTwo.ArtinLift
open Deformations
variable {k : Type u} [Field k] {A B : ArtinBase k}

abbrev kernel (e : SmallExtension A B) := RingHom.ker e.π.toRingHom

/-- An affine lift, presented by its coordinate ring and the quotient map to
the given chart. The kernel condition expresses base change along π. -/
def HasLift (e : SmallExtension A B) {S : Type u} [CommRing S] (b : B.ring →+* S) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (a : A.ring →+* R) (q : R →+* S),
    a.Smooth ∧ Function.Surjective q ∧ q.comp a = b.comp e.π.toRingHom ∧
    RingHom.ker q = (kernel e).map a

def chartMap (D : SchemeOverRing B.ring) (U : D.left.Opens) : B.ring →+* Γ(D.left,U) :=
  ((Scheme.ΓSpecIso (.of B.ring)).inv ≫ D.hom.appTop ≫
    D.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom

abbrev markedAut (e : SmallExtension A B) (R : Type u) [CommRing R] [Algebra A.ring R] :=
  {f : R ≃ₐ[A.ring] R // ∀ x, f x - x ∈ (kernel e).map (algebraMap A.ring R)}

abbrev coeff (e : SmallExtension A B) := ↥(kernel e)

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra A.ring R]
  [Algebra k R] [Algebra k S]

/-- q identifies S with the special fibre. -/
def Fibre (A : ArtinBase k) {T : Type u} [CommRing T] [Algebra k T] [Algebra A.ring T]
    (q : T →ₐ[k] S) : Prop :=
  Function.Surjective q ∧ RingHom.ker q.toRingHom =
    (IsLocalRing.maximalIdeal A.ring).map (algebraMap A.ring T)

/-- Write the tensor with I in coordinates in an arbitrary finite basis.
The formula holds for *every* lift of the coefficient functions. -/
def Expansion {e : SmallExtension A B} {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))
    (q : R →ₐ[k] S) (f : markedAut e R) (d : Fin n → Derivation k S S) : Prop :=
  ∀ x : R, ∀ y : Fin n → R, (∀ i, q (y i) = d i (q x)) →
    f.val x = x + ∑ i, (b i).val • y i

end GeoVolumeTwo.ArtinLift

namespace Specs.GeoVolumeTwo.ArtinLift
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Deformations _root_.GeoVolumeTwo.ArtinLift

def cover : Prop :=
  ∀ {k : Type u} [Field k] {A B : ArtinBase k} (e : SmallExtension A B)
    {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] (D : Deformation X B),
    (∃ (n : ℕ) (U : Fin n → D.space.left.Opens), (⨆ i, U i) = ⊤ ∧
      ∀ i, IsAffineOpen (U i) ∧ (chartMap (B := B) D.space (U i)).Smooth ∧
        HasLift e (chartMap (B := B) D.space (U i))) ∧
    ∀ U V : D.space.left.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V)

def liftAffine : Prop :=
  ∀ {k : Type u} [Field k] {A B : ArtinBase k} (e : SmallExtension A B)
    {S : Type u} [CommRing S] (b : B.ring →+* S), b.Smooth → HasLift e b

def compare : Prop :=
  ∀ {k : Type u} [Field k] {A B : ArtinBase k} (e : SmallExtension A B)
    {R T : Type u} [CommRing R] [CommRing T] [Algebra A.ring R] [Algebra A.ring T]
    [Algebra.Smooth A.ring R] [Algebra.Smooth A.ring T]
    (g : (R ⧸ (kernel e).map (algebraMap A.ring R)) ≃ₐ[A.ring]
      (T ⧸ (kernel e).map (algebraMap A.ring T))),
    ∃ f : R ≃ₐ[A.ring] T, ∀ x, Ideal.Quotient.mk _ (f x) = g (Ideal.Quotient.mk _ x)

def finiteKernel : Prop :=
  ∀ {k : Type u} [Field k] {A B : ArtinBase k} (e : SmallExtension A B),
    Module.Finite k (coeff e)

def automorphisms : Prop :=
  ∀ {k : Type u} [Field k] {A B : ArtinBase k} (e : SmallExtension A B)
    {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))
    {R S : Type u} [CommRing R] [CommRing S] [Algebra A.ring R] [Algebra k R]
    [IsScalarTower k A.ring R] [Algebra k S] [Algebra.Smooth A.ring R]
    (q : R →ₐ[k] S), Fibre A q →
    ∃ E : markedAut e R ≃ (Fin n → Derivation k S S),
      (∀ f, Expansion b q f (E f)) ∧
      ∀ (f g h : markedAut e R), h.val = f.val.trans g.val → E h = E f + E g

/-- Includes restriction to smaller affine opens and conjugation by isomorphisms. -/
def natural : Prop :=
  ∀ {k : Type u} [Field k] {A B : ArtinBase k} (e : SmallExtension A B)
    {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))
    {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra A.ring R] [Algebra A.ring T] [Algebra k R] [Algebra k T]
    [IsScalarTower k A.ring R] [IsScalarTower k A.ring T] [Algebra k S] [Algebra k U]
    [Algebra.Smooth A.ring R] [Algebra.Smooth A.ring T]
    (q : R →ₐ[k] S) (p : T →ₐ[k] U), Fibre A q → Fibre A p →
    ∀ (a : R →ₐ[A.ring] T) (c : S →ₐ[k] U), (∀ x, p (a x) = c (q x)) →
    ∀ (f : markedAut e R) (g : markedAut e T) (d : Fin n → Derivation k S S)
      (l : Fin n → Derivation k U U), Expansion b q f d → Expansion b p g l →
    ((∀ x, a (f.val x) = g.val (a x)) ↔ ∀ i x, c (d i x) = l i (c x))

open scoped TensorProduct

/-- Evaluation of the upstream tangent sections at an affine open, in the
same coordinates as the expansion of a marked automorphism. -/
def affineTangent : Prop :=
  ∀ {k : Type u} [Field k] (Y : SchemeOverRing k) (U : Y.left.Opens), IsAffineOpen U →
    letI := sectionAlgebra Y U
    ∃ L : tangentSections Y U ≃ₗ[k] Derivation k Γ(Y.left,U) Γ(Y.left,U),
      (∀ d, L d = d.val ⟨U,show U ≤ U from le_rfl⟩) ∧
      ∀ {A B : ArtinBase k} (e : SmallExtension A B) {n : ℕ}
        (b : Module.Basis (Fin n) k (coeff e)),
        ∃ E : (tangentSections Y U ⊗[k] coeff e) ≃ₗ[k]
            (Fin n → Derivation k Γ(Y.left,U) Γ(Y.left,U)),
          ∀ d i j, E (d ⊗ₜ[k] b i) j = if i = j then L d else 0

end Specs.GeoVolumeTwo.ArtinLift
