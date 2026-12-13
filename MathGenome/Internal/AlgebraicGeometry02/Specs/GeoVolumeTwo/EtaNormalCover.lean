import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSmoothNormal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Normalization
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsor
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.EtaTorsor
open Specs.SchemeFoundations.NormalSchemes
open scoped AlgebraicGeometry nonZeroDivisors
universe u
noncomputable section
namespace GeoVolumeTwo.EtaNormalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The total generic algebra is a product of separable fields. The map
from the generic cover's sections identifies both integral closures. -/
def Chart (B C : Type u) [CommRing B] [IsDomain B] [CommRing C] [Algebra B C] : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
    (_ : ∀ i, Algebra (FractionRing B) (L i)) (_ : ∀ i, Algebra B (L i))
    (_ : ∀ i, IsScalarTower B (FractionRing B) (L i)),
    (∀ i, Module.Finite (FractionRing B) (L i) ∧ Algebra.IsSeparable (FractionRing B) (L i)) ∧
    ∃ a : C →ₐ[B] (∀ i, L i), Function.Injective a ∧
      (letI := a.toRingHom.toAlgebra
       IsLocalization (Algebra.algebraMapSubmonoid C B⁰) (∀ i, L i)) ∧
      ∀ x : ∀ i, L i, _root_.IsIntegral B x → ∃ c, a c = x

def Model {X T : Scheme.{u}} (p : T ⟶ X) [QuasiCompact p] [QuasiSeparated p] : Prop :=
  IsFinite p.fromNormalization ∧ isNormal p.normalization ∧ Surjective p.fromNormalization ∧
  (∀ U : X.Opens, ∀ [Nonempty U], IsAffineOpen U →
    ∃ _ : IsDomain Γ(X,U), letI := (p.app U).hom.toAlgebra
    Chart Γ(X,U) Γ(T,p ⁻¹ᵁ U)) ∧
  ∀ U : X.Opens, IsIso (p.normalizationPullback U.ι)

def UniqueModel {X D T : Scheme.{u}} (j : D ⟶ X) (q : T ⟶ D)
    [QuasiCompact (q ≫ j)] [QuasiSeparated (q ≫ j)] : Prop :=
  let p := q ≫ j
  IsPullback q p.toNormalization j p.fromNormalization ∧
  ∀ (U : X.Opens) (Z : Scheme.{u}) (g : Z ⟶ U.toScheme) [IsFinite g] [Etale g]
    (a : pullback p U.ι ⟶ Z),
    IsPullback (pullback.map p U.ι j U.ι q (𝟙 _) (𝟙 _) (by simp [p]) (by simp))
      a (pullback.snd j U.ι) g →
    ∃! b : pullback p.fromNormalization U.ι ⟶ Z,
      IsIso b ∧ b ≫ g = pullback.snd _ _ ∧
      pullback.map p U.ι p.fromNormalization U.ι p.toNormalization
        (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ b = a

def Action {X T : Scheme.{u}} (p : T ⟶ X) [QuasiCompact p] [QuasiSeparated p]
    {M : Type u} [Group M] (r : M → (T ⟶ T)) : Prop :=
  ∃ s : M → (p.normalization ⟶ p.normalization), RightLaws s ∧
    (∀ m, s m ≫ p.fromNormalization = p.fromNormalization ∧
      p.toNormalization ≫ s m = r m ≫ p.toNormalization) ∧
    ∀ [Etale p.fromNormalization],
      let Y := Scheme.Etale.mk p.fromNormalization
      ∃ t : M → (Y ⟶ Y), (∀ m, (t m).left = s m) ∧ SchemeTorsor Y t

end GeoVolumeTwo.EtaNormalCover

namespace Specs.GeoVolumeTwo.EtaNormalCover
open _root_.GeoVolumeTwo.EtaNormalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def total : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [Smooth f] [GeometricallyConnected f]
    [QuasiCompact f] [IsSeparated f], IsIntegral X ∧ isNormal X

def traceFinite : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B]
    (ι : Type u) [Finite ι] (L : ι → Type u) [∀ i, Field (L i)]
    [∀ i, Algebra (FractionRing B) (L i)] [∀ i, Algebra B (L i)]
    [∀ i, IsScalarTower B (FractionRing B) (L i)]
    [∀ i, Module.Finite (FractionRing B) (L i)] [∀ i, Algebra.IsSeparable (FractionRing B) (L i)],
    Module.Finite B (integralClosure B (∀ i, L i))

def localization : Prop :=
  ∀ (R S Rf Sf : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [CommRing Rf] [CommRing Sf] [Algebra R Rf] [Algebra S Sf]
    [Algebra Rf Sf] [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]
    (M : Submonoid R) [IsLocalization M Rf] [IsLocalization (Algebra.algebraMapSubmonoid S M) Sf]
    [Algebra (integralClosure R S) (integralClosure Rf Sf)]
    [IsScalarTower (integralClosure R S) (integralClosure Rf Sf) Sf]
    [IsScalarTower R (integralClosure R S) (integralClosure Rf Sf)],
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R S) M)
      (integralClosure Rf Sf)

def cover : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [Smooth f] [GeometricallyConnected f]
    [QuasiCompact f] [IsSeparated f],
    let j := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))))
    ∀ (M : Type u) [Group M] [Finite M] (Y : (pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))))).Etale)
      (r : M → (Y ⟶ Y)), SchemeTorsor Y r →
      ∃ (_ : QuasiCompact (Y.hom ≫ j)) (_ : QuasiSeparated (Y.hom ≫ j)),
        Model (Y.hom ≫ j) ∧ UniqueModel j Y.hom ∧ Action (Y.hom ≫ j) (fun m => (r m).left)

end Specs.GeoVolumeTwo.EtaNormalCover
