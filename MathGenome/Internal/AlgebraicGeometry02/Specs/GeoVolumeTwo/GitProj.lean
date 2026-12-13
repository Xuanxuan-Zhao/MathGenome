import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GIT02
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Veronese
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Opposite
open LinearAlgebraicGroups WithConv RepTheorySurvey.Invariants.Specs
open HomogeneousLocalization GeoVolumeTwo.GitClosed
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GitProj
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {R : Type u} [CommRing R] [Algebra k R] (ρ : RationalAlgebraAction H R)
  (A : ℕ → AddSubgroup R) [GradedRing A]

/-- Work directly with the homogeneous coordinate algebra and its specified
graded coaction. No standard generation or saturation is needed. -/
structure Linearized : Prop where
  scalars : ∀ a : k, algebraMap k R a ∈ A 0
  constants : ∀ x ∈ A 0, ∃ a : k, algebraMap k R a = x
  graded : ∀ n : ℕ, ∃ p : R →ₗ[k] R, (∀ x, p x = (DirectSum.decompose A x n : R)) ∧
    ∀ x, ρ.coaction (p x) = p.rTensor H (ρ.coaction x)

def gr (n : ℕ) : AddSubgroup (B ρ) := (A n).comap (B ρ).val.toRingHom.toAddMonoidHom

def ss : (Proj A).Opens :=
  ⨆ (n : ℕ) (_ : 0 < n) (f : B ρ) (_ : f ∈ gr ρ A n), Proj.basicOpen A (f : R)

variable [GradedRing (gr ρ A)]
def inc : gr ρ A →+*ᵍ A where
  __ := (B ρ).val.toRingHom
  map_mem := fun h => h

def pull (f : B ρ) (a : R →ₐ[k] R ⊗[k] H)
    (ha : a f = (f : R) ⊗ₜ[k] (1 : H)) :
    Localization.Away (f : R) →+* Localization.Away ((f : R) ⊗ₜ[k] (1 : H)) :=
  IsLocalization.map (M := Submonoid.powers (f : R)) (T := Submonoid.powers ((f : R) ⊗ₜ[k] (1 : H))) _ a.toRingHom
    (by rintro _ ⟨m,rfl⟩; exact ⟨m, by change _ = a _; rw [map_pow,ha]⟩)

/-- Equalizer of action and projection in the localized cone. -/
def fixed (f : B ρ) (z : Away A (f : R)) : Prop :=
  pull ρ f ρ.coaction (sub_eq_zero.mp f.property) z.val =
  pull ρ f proj rfl z.val

def charts : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (f : B ρ) (hf : f ∈ gr ρ A d),
    Function.Injective (Away.map (inc ρ A) f) ∧
    (∀ z, z ∈ Set.range (Away.map (inc ρ A) f) ↔ fixed ρ A f z) ∧
    ∀ (e : ℕ) (_ : 0 < e) (g : B ρ) (hg : g ∈ gr ρ A e),
      let hf' : (f : R) ∈ A d := hf
      let hg' : (g : R) ∈ A e := hg
      (Away.map (inc ρ A) f (Away.isLocalizationElem hf hg) =
        Away.isLocalizationElem hf' hg') ∧
      (letI := (awayMap A hg' (show (f : R) * g = _ from rfl)).toAlgebra
       IsLocalization.Away (Away.isLocalizationElem hf' hg') (Away A ((f : R) * g))) ∧
      (letI := (awayMap (gr ρ A) hg (show f * g = _ from rfl)).toAlgebra
       IsLocalization.Away (Away.isLocalizationElem hf hg) (Away (gr ρ A) (f * g)))

def scalar (h : Linearized ρ A) : k →+* A 0 where
  toFun a := ⟨algebraMap k R a, h.scalars a⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def invScalar (h : Linearized ρ A) : k →+* gr ρ A 0 where
  toFun a := ⟨algebraMap k (B ρ) a, h.scalars a⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def source (h : Linearized ρ A) : SchemeOverRing k :=
  Over.mk ((ss ρ A).ι ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (scalar ρ A h)))

def target (h : Linearized ρ A) : SchemeOverRing k :=
  Over.mk (Proj.toSpecZero (gr ρ A) ≫ Spec.map (CommRingCat.ofHom (invScalar ρ A h)))

def glued (h : Linearized ρ A) (p : source ρ A h ⟶ target ρ A h) : Prop :=
  ∀ (d : ℕ) (hd : 0 < d) (f : B ρ) (hf : f ∈ gr ρ A d),
    p.left ⁻¹ᵁ Proj.basicOpen (gr ρ A) f = (ss ρ A).ι ⁻¹ᵁ Proj.basicOpen A (f : R) ∧
    ∃ j : Spec (.of (Away A (f : R))) ⟶ (ss ρ A).toScheme,
      j ≫ (ss ρ A).ι = Proj.awayι A (f : R) hf hd ∧
      j ≫ p.left = Spec.map (CommRingCat.ofHom (Away.map (inc ρ A) f)) ≫
        Proj.awayι (gr ρ A) f hf hd

def conePoint {D : TestAlgebra k} (x : R →ₐ[k] D) {f : R} {d : ℕ}
    (hf : f ∈ A d) (hd : 0 < d) (hu : IsUnit (x f)) : Spec (.of D) ⟶ Proj A :=
  Spec.map (CommRingCat.ofHom ((Localization.awayLift x.toRingHom f hu).comp
    (algebraMap (Away A f) (Localization.Away f)))) ≫ Proj.awayι A f hf hd

def induced (h : Linearized ρ A) (G : Grp (SchemeOver k))
    (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
    [ModObj G.X (source ρ A h)] : Prop :=
  ∀ (D : TestAlgebra k) (x : R →ₐ[k] D) (g : H →ₐ[k] D)
    (d : ℕ) (hd : 0 < d) (f : B ρ) (hf : f ∈ gr ρ A d) (hu : IsUnit (x f)),
    let y := (GIT.pair (H := H) x g).comp ρ.coaction
    ∃ (z : Points (source ρ A h) D) (hv : IsUnit (y f)),
      z.left ≫ (ss ρ A).ι = conePoint A (D := D) x (f := (f : R)) hf hd hu ∧
      (lift z (e.hom.app D (toConv g)) ≫ rightMap G.X (source ρ A h)).left ≫
        (ss ρ A).ι = conePoint A (D := D) y (f := (f : R)) hf hd hv

open MonoidalCategory in
def universal (G : Grp (SchemeOver k)) {X Y : SchemeOver k} [ModObj G.X X]
    (p : X ⟶ Y) : Prop :=
  GIT.goodQuotient G.X p ∧
  (∀ (Z : SchemeOver k) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (q : X ⟶ Z), GIT.invariantMap G.X q → ∃! t : Y ⟶ Z, p ≫ t = q) ∧
  ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (y : FieldPoint Y K),
    let T : SchemeOver k := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    ∃! O : Set (T ⊗ X).left, IsClosed O ∧
      ∃ x : FieldPoint X K, x ≫ p = y ∧ GIT.orbit G.X x = O

end GeoVolumeTwo.GitProj

namespace Specs.GeoVolumeTwo.GitProj
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.GitProj

def grading : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}
    {R : Type u} [CommRing R] [Algebra k R] (ρ : RationalAlgebraAction H R)
    (A : ℕ → AddSubgroup R) [GradedRing A], Linearized ρ A → Nonempty (GradedRing (gr ρ A))

def localization : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}
    {R : Type u} [CommRing R] [Algebra k R] (ρ : RationalAlgebraAction H R)
    (A : ℕ → AddSubgroup R) [GradedRing A] [GradedRing (gr ρ A)], charts ρ A

def projective : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (ρ : RationalAlgebraAction H R) (A : ℕ → AddSubgroup R) [GradedRing A]
    [GradedRing (gr ρ A)] (h : Linearized ρ A), rationalLinearlyReductive H →
      Function.Surjective (invScalar ρ A h) ∧ ClassicallyProjective (Proj.toSpecZero (gr ρ A))

def glue : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}
    {R : Type u} [CommRing R] [Algebra k R] (ρ : RationalAlgebraAction H R)
    (A : ℕ → AddSubgroup R) [GradedRing A] [GradedRing (gr ρ A)]
    (h : Linearized ρ A), ∃ p, glued ρ A h p

def quotient : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {H : HopfAlgebraCategory k}
    [Algebra.Smooth k H] {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (ρ : RationalAlgebraAction H R) (A : ℕ → AddSubgroup R) [GradedRing A]
    [GradedRing (gr ρ A)] (h : Linearized ρ A), rationalLinearlyReductive H →
    ∀ (G : Grp (SchemeOver k)) (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
      (p : source ρ A h ⟶ target ρ A h), glued ρ A h p →
        ∃ _ : ModObj G.X (source ρ A h), induced ρ A h G e ∧ universal G p
end Specs.GeoVolumeTwo.GitProj
