import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DAG01
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion

open CategoryTheory
open DerivedFormalization.Affine
open NonpositiveCDGA
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open Specs.GeoVolumeTwo.DgModels (signedTensor coproduct algebraTensor comparisonMap)

universe u v
namespace Specs.GeoVolumeTwo.DAG02
noncomputable section
variable {k : Type u} [Field k] [CharZero k] {A B C : NonpositiveCDGA.{u,v} k}

abbrev image (p : A ⟶ B) : A.DegreeZero →ₐ[k] B.DegreeZero :=
  CommDGAlgebra.degreeZeroMap (A := A.toCommDGAlgebra) (B := B.toCommDGAlgebra) p

abbrev times (a : A.DegreeZero) {i : ℤ} (x : A.complex.X i) :=
  A.mul i 0 i (add_zero i) x a

/-- Fraction criterion in each graded piece. Since p is a chain map
and the denominator is closed, the differential acts on numerators. -/
structure Graded (a : A.DegreeZero) (p : A ⟶ B) : Prop where
  unit : IsUnit (image p a)
  clear (i : ℤ) (y : B.complex.X i) :
    ∃ (n : ℕ) (x : A.complex.X i), times (A := B) (image p a ^ n) y = p.chainMap.f i x
  torsion (i : ℤ) (x : A.complex.X i) : p.chainMap.f i x = 0 →
    ∃ n : ℕ, times (A := A) (a ^ n) x = 0

def Boundary {i : ℤ} (x : A.complex.X i) : Prop :=
  ∃ y : A.complex.X (i-1), A.complex.d (i-1) i y = x

/-- The localized-module criterion on cycles modulo boundaries.
The target action is invertible already on chains by Graded.unit. -/
structure Cohomology (a : A.DegreeZero) (p : A ⟶ B) : Prop where
  fractions (i : ℤ) (y : B.complex.X i) : B.complex.d i (i+1) y = 0 →
    ∃ (n : ℕ) (x : A.complex.X i), A.complex.d i (i+1) x = 0 ∧
      times (A := B) (image p a ^ n) y = p.chainMap.f i x
  kernel (i : ℤ) (x : A.complex.X i) : A.complex.d i (i+1) x = 0 →
    (Boundary (A := B) (p.chainMap.f i x) ↔
      ∃ n : ℕ, Boundary (A := A) (times (A := A) (a ^ n) x))

def principal : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] (A : NonpositiveCDGA.{u,v} k) (f : A.H0),
    (∃ a, A.h0Class a = f) ∧
    ∀ a, A.h0Class a = f → ∃ (B : NonpositiveCDGA.{u,v} k) (p : A ⟶ B), Graded a p

def properties : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : NonpositiveCDGA.{u,v} k}
    (a : A.DegreeZero) (p : A ⟶ B), Graded a p →
    Cohomology a p ∧ (signedTensor k).KFlat (underlying p) ∧
    (letI := (h0Map p).toRingHom.toAlgebra
     IsLocalization.Away (A.h0Class a) B.H0) ∧
    (∀ (C : NonpositiveCDGA.{u,v} k) (g : A ⟶ C), IsUnit (image g a) →
      ∃! l : B ⟶ C, p ≫ l = g) ∧
    (IsUnit (A.h0Class a) → IsQuasiIso p)

def restrictions : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B C : NonpositiveCDGA.{u,v} k}
    (a b : A.DegreeZero) (p : A ⟶ B) (q : B ⟶ C),
    Graded a p → Graded (image p b) q → Graded (a*b) (p ≫ q) ∧
      (A.h0Class a = A.h0Class b → IsQuasiIso q)

def independence : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B C : NonpositiveCDGA.{u,v} k}
    (a b : A.DegreeZero) (p : A ⟶ B) (q : A ⟶ C),
    Graded a p → Graded b q → A.h0Class a = A.h0Class b →
    ∃ (D : NonpositiveCDGA.{u,v} k) (r : B ⟶ D) (s : C ⟶ D),
      p ≫ r = q ≫ s ∧ Graded (a*b) (p ≫ r) ∧ IsQuasiIso r ∧ IsQuasiIso s

def pullback : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B C : NonpositiveCDGA.{u,v} k}
    (a : A.DegreeZero) (p : A ⟶ C) (g : A ⟶ B), Graded a p →
    Graded (image g a) ((coproduct k).inl g p) ∧
    ∀ P : Resolution g,
      IsQuasiIso (comparisonMap (g := p) P.augmentation (𝟙 C) P.commutes (Category.comp_id p))

/-- Numerator differential and the dependence of the action on the
class in H⁰, expressed directly on representatives. -/
def fractionRules : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : NonpositiveCDGA.{u,v} k}
    (a : A.DegreeZero) (p : A ⟶ B), Graded a p →
    (∀ (i : ℤ) (n : ℕ) (x : A.complex.X i) (y : B.complex.X i),
      times (A := B) (image p a ^ n) y = p.chainMap.f i x →
      times (A := B) (image p a ^ n) (B.complex.d i (i+1) y) =
        p.chainMap.f (i+1) (A.complex.d i (i+1) x)) ∧
    (∀ (i : ℤ) (x : A.complex.X i), A.complex.d i (i+1) x = 0 →
      ∀ b : A.DegreeZero, A.h0Class a = A.h0Class b →
        Boundary (A := A) (times (A := A) a x - times (A := A) b x))

open AlgebraicGeometry PrimeSpectrum in
def geometry : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : NonpositiveCDGA.{u,v} k}
    (a : A.DegreeZero) (p : A ⟶ B), Graded a p →
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (h0Map p).toRingHom)) ∧
    Set.range (comap (h0Map p).toRingHom) = (basicOpen (A.h0Class a) : Set (PrimeSpectrum A.H0)) ∧
    (∀ b : A.DegreeZero, basicOpen (A.h0Class (a*b)) =
      basicOpen (A.h0Class a) ⊓ basicOpen (A.h0Class b)) ∧
    (∀ (C : NonpositiveCDGA.{u,v} k) (g : A ⟶ C),
      comap (h0Map g).toRingHom ⁻¹' (basicOpen (A.h0Class a) : Set (PrimeSpectrum A.H0)) =
        (basicOpen (C.h0Class (image g a)) : Set (PrimeSpectrum C.H0)))

end
end Specs.GeoVolumeTwo.DAG02
