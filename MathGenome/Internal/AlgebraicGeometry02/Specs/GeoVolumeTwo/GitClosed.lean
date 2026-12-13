import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GIT01

open LinearAlgebraicGroups RepTheorySurvey.Invariants.Specs PrimeSpectrum
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GitClosed
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A)

abbrev B := rationalFixedSubalgebra ρ
abbrev proj : A →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeLeft

def stableIdeal (I : Ideal A) : Prop :=
  ∀ x ∈ I, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k H)
    (ρ.coaction x) = 0

def stableSet (Z : Set (PrimeSpectrum A)) : Prop :=
  comap ρ.coaction.toRingHom ⁻¹' Z = comap (proj (k := k) (H := H) (A := A)).toRingHom ⁻¹' Z

def quotientMap := comap (B ρ).val.toRingHom

def actionLinear : A →ₗ[B ρ] A ⊗[k] H where
  toFun := ρ.coaction
  map_add' := map_add _
  map_smul' b x := by
    change ρ.coaction ((b : A) * x) = (b : A) • ρ.coaction x
    rw [map_mul, show ρ.coaction (b : A) = (b : A) ⊗ₜ[k] (1 : H) from sub_eq_zero.mp b.property]
    exact (Algebra.smul_def (b : A) (ρ.coaction x)).symm

def projectionLinear : A →ₗ[B ρ] A ⊗[k] H where
  toFun := proj
  map_add' := map_add _
  map_smul' b x := by
    change ((b : A) * x) ⊗ₜ[k] (1 : H) = (b : A) • (x ⊗ₜ[k] (1 : H))
    rw [TensorProduct.smul_tmul']
    rfl

/-- On Spec C over the quotient the two arrows on functions are obtained
by tensoring the coaction and projection with C. This includes every D(b)
(C = B[1/b]) and every geometric point (C an algebraically closed field). -/
def equalizerOn (C : Type u) [CommRing C] [Algebra (B ρ) C] : Prop :=
  Function.Injective (algebraMap C (C ⊗[B ρ] A)) ∧
  ∀ s : C ⊗[B ρ] A, (∃ t : C, algebraMap C _ t = s) ↔
    (actionLinear ρ).baseChange C s = (projectionLinear ρ).baseChange C s

end GeoVolumeTwo.GitClosed
namespace Specs.GeoVolumeTwo.GitClosed
open _root_.GeoVolumeTwo.GitClosed

def universalEqualizer : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}
    {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A),
    rationalLinearlyReductive H → ∀ (C : Type u) [CommRing C] [Algebra (B ρ) C],
      equalizerOn ρ C

def images : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}
    {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A),
    rationalLinearlyReductive H →
    Function.Surjective (quotientMap ρ) ∧
    ∀ I : Ideal A, stableIdeal ρ I →
      quotientMap ρ '' zeroLocus I = zeroLocus (I.comap (B ρ).val : Set (B ρ))

def closedSets : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {H : HopfAlgebraCategory k}
    [Algebra.Smooth k H] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (ρ : RationalAlgebraAction H A),
    rationalLinearlyReductive H →
    ∀ Z, IsClosed Z → stableSet ρ Z →
      stableIdeal ρ (vanishingIdeal Z) ∧ IsClosed (quotientMap ρ '' Z) ∧
      ∀ W, IsClosed W → stableSet ρ W → Disjoint Z W →
        Disjoint (quotientMap ρ '' Z) (quotientMap ρ '' W)
end Specs.GeoVolumeTwo.GitClosed

namespace GeoVolumeTwo.GitClosed
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A)

def actionOver : A →ₐ[B ρ] A ⊗[k] H where
  __ := ρ.coaction.toRingHom
  commutes' b := sub_eq_zero.mp b.property

def projectionOver : A →ₐ[B ρ] A ⊗[k] H where
  __ := (proj (A := A) (H := H)).toRingHom
  commutes' _ := rfl

section
variable {R : Type u} [CommRing R] (U : Set (PrimeSpectrum R))

def liesOver (C : Type u) [CommRing C] [Algebra R C] : Prop :=
  ∀ p : PrimeSpectrum C, comap (algebraMap R C) p ∈ U

/-- Regular functions as morphisms to the affine line in the functor of
points description. The domain is the inverse image of U in Spec S. -/
structure Regular (S : Type u) [CommRing S] [Algebra R S] where
  val : ∀ (C : Type u) [CommRing C] [Algebra R C], liesOver U C → (S →ₐ[R] C) → C
  natural : ∀ (C D : Type u) [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
    (hc : liesOver U C) (hd : liesOver U D) (x : S →ₐ[R] C) (f : C →ₐ[R] D),
    f (val C hc x) = val D hd (f.comp x)

/-- Equalizer of pullbacks on regular functions over U, tested on all
affines, including nonreduced test schemes. -/
def descent {S D : Type u} [CommRing S] [CommRing D] [Algebra R S] [Algebra R D]
    (f g : S →ₐ[R] D) : Prop :=
  ∀ s : Regular U S,
    (∀ (C : Type u) [CommRing C] [Algebra R C] (hc : liesOver U C) (x : D →ₐ[R] C),
      s.val C hc (x.comp f) = s.val C hc (x.comp g)) ↔
    ∃! t : Regular U R, ∀ (C : Type u) [CommRing C] [Algebra R C]
      (hc : liesOver U C) (x : S →ₐ[R] C),
      t.val C hc (Algebra.ofId R C) = s.val C hc x
end
end GeoVolumeTwo.GitClosed

namespace Specs.GeoVolumeTwo.GitClosed
open _root_.GeoVolumeTwo.GitClosed
def sheaf : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}
    {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A),
    rationalLinearlyReductive H → ∀ U : TopologicalSpace.Opens (PrimeSpectrum (B ρ)),
      descent U (actionOver ρ) (projectionOver ρ)
end Specs.GeoVolumeTwo.GitClosed
