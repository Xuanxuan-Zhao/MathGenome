import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeNormalization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Specs.SchemeFoundations.NormalizationAffineComparison

open Specs.SchemeFoundations.IntegralSchemeNormalization
open scoped AlgebraicGeometry

universe u

/-- Affine sections of the normalization, with both the structural map from the base
and the restriction to the function field. -/
def AffineSections : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U], IsAffineOpen U →
    ∃ e : Γ(normalization X, (fromNormalization X) ⁻¹ᵁ U) ≅
        CommRingCat.of (integralClosure Γ(X, U) X.functionField),
      (fromNormalization X).app U ≫ e.hom = CommRingCat.ofHom (algebraMap _ _) ∧
      e.hom ≫ CommRingCat.ofHom (integralClosure Γ(X, U) X.functionField).val.toRingHom =
        (genericPointMorphism X).toNormalization.appLE ((fromNormalization X) ⁻¹ᵁ U) ⊤
          (by
            rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
            have hη : genericPoint X ∈ U :=
              ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by
                simpa using ‹Nonempty U›)
            apply top_le_iff.mpr (Scheme.preimage_eq_top_of_closedPoint_mem _ _)
            simpa [genericPointMorphism] using hη) ≫
          (Scheme.ΓSpecIso X.functionField).hom

/-- The restricted structure morphism is the spectrum of the indicated inclusion. -/
def AffineRestriction : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U),
    ∃ e : ((fromNormalization X) ⁻¹ᵁ U).toScheme ≅
        Spec (CommRingCat.of (integralClosure Γ(X, U) X.functionField)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U)
          (integralClosure Γ(X, U) X.functionField))) =
        (fromNormalization X ∣_ U) ≫ hU.isoSpec.hom

def Normal : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X], Specs.SchemeFoundations.NormalSchemes.isNormal (normalization X)

def Integral : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X], IsIntegral (normalization X)

def Finite : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f], IsFinite (fromNormalization X)

def Surjective : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X], Function.Surjective (fromNormalization X)

/-- Over the spectrum of the function field the normalization map becomes the identity,
with the canonical map to the normalization as the other projection. -/
def GenericPullback : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X],
    IsPullback (genericPointMorphism X).toNormalization (𝟙 (Spec X.functionField))
      (fromNormalization X) (genericPointMorphism X)

def GenericFiber : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X],
    IsIso ((fromNormalization X).fiberToSpecResidueField (genericPoint X))

end Specs.SchemeFoundations.NormalizationAffineComparison
