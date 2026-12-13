import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteNormalizationTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes
universe u
noncomputable section

namespace GeoVolumeTwo
variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

/-- Relative normalization of this map glues the integral closures by localization. -/
abbrev extensionPoint : Spec (CommRingCat.of L) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ genericPointMorphism X

abbrev componentField {A : Type u} [CommRing A] (p : minimalPrimes A) :=
  letI : p.val.IsPrime := Ideal.minimalPrimes_isPrime p.property
  FractionRing (A ⧸ p.val)

instance componentAlgebra {A : Type u} [CommRing A] (p : minimalPrimes A) :
    Algebra A (componentField p) :=
  ((algebraMap (A ⧸ p.val) (componentField p)).comp (Ideal.Quotient.mk p.val)).toAlgebra

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.Normalization
open _root_.GeoVolumeTwo

def ordinary : Prop := Specs.SchemeFoundations.FiniteNormalizationTheorem.FiniteNormalization.{u}

def normalOpen : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (U : X.Opens),
    (U : Set X) ⊆ normalLocus X → IsIso (fromNormalization X ∣_ U)

def extension : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
    [Module.Finite X.functionField L],
    let p := extensionPoint X L
    IsIntegral p.normalization ∧ isNormal p.normalization ∧
    IsIntegralHom p.fromNormalization ∧ Function.Surjective p.fromNormalization ∧
    (∀ (U : X.Opens) [Nonempty U] (_ : IsAffineOpen U),
      letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
      ∃ e : Γ(p.normalization, p.fromNormalization ⁻¹ᵁ U) ≅
        CommRingCat.of (integralClosure Γ(X,U) L),
        p.fromNormalization.app U ≫ e.hom = CommRingCat.ofHom (algebraMap _ _)) ∧
    (∀ (Y : Scheme.{u}) [IsIntegral Y], isNormal Y →
      ∀ (f : Y ⟶ X) [IsDominant f] (a : Spec Y.functionField ⟶ Spec (CommRingCat.of L)),
      a ≫ p = genericPointMorphism Y ≫ f →
      ∃! g : Y ⟶ p.normalization, g ≫ p.fromNormalization = f ∧
        genericPointMorphism Y ≫ g = a ≫ p.toNormalization) ∧
    (∀ (k : Type u) [Field k] (s : X ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType s] [QuasiCompact s], IsFinite p.fromNormalization)

def reducedCharts : Prop :=
  ∀ (A : Type u) [CommRing A] [IsReduced A] [IsNoetherianRing A],
    (∀ x : (p : minimalPrimes A) → componentField p,
      IsIntegral A x ↔ ∀ p, IsIntegral (A ⧸ p.val) (x p)) ∧
    (∀ (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A],
      Module.Finite A (integralClosure A ((p : minimalPrimes A) → componentField p)))

end Specs.GeoVolumeTwo.Normalization
