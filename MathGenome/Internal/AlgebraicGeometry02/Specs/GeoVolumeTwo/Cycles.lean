import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperFlatChowBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Tower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct AlgebraicGeometry
open SchemeFoundations.ChowCycleSpecs

universe u
noncomputable section

namespace GeoVolumeTwo

/-- Rational coefficients by extension of scalars from the integral Chow quotient. -/
abbrev ChowQ (X : Scheme.{u}) [IsNoetherian X] (r : ℤ) := ℚ ⊗[ℤ] Chow X r

/-- Extension of a map of Chow groups, linear over the new coefficient field. -/
def rationalMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] B :=
  f.toIntLinearMap.baseChange ℚ

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.Cycles

open _root_.GeoVolumeTwo
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)
open Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)

/- The integral operations and their statements use the canonical MathGenome definitions. -/
def CyclesType := _root_.SchemeFoundations.ChowCycleSpecs.CyclesType.{u}
def CyclesValue : CyclesType.{u} := @_root_.SchemeFoundations.ChowCycleSpecs.Cycles.{u}

def RationalEquivalenceType := _root_.SchemeFoundations.ChowCycleSpecs.RationalEquivalenceType.{u}
def RationalEquivalenceValue : RationalEquivalenceType.{u} := @_root_.SchemeFoundations.ChowCycleSpecs.RationalEquivalence.{u}

def ChowType := _root_.SchemeFoundations.ChowCycleSpecs.ChowType.{u}
def ChowValue : ChowType.{u} := @_root_.SchemeFoundations.ChowCycleSpecs.Chow.{u}

def properPushType := _root_.SchemeFoundations.ChowCycleSpecs.properPushType.{u}
def properPushValue : properPushType.{u} := @_root_.SchemeFoundations.ChowCycleSpecs.properPush.{u}

def flatPullType := _root_.SchemeFoundations.ChowCycleSpecs.flatPullType.{u}
def flatPullValue : flatPullType.{u} := @_root_.SchemeFoundations.ChowCycleSpecs.flatPull.{u}

def principalImageFullType : Prop :=
  _root_.SchemeFoundations.ChowCycleSpecs.principalImageFullType.{u}

def flatPullSingleType : Prop :=
  _root_.SchemeFoundations.ChowCycleSpecs.flatPullSingleType.{u}

def flatInverseImagePureType : Prop :=
  _root_.SchemeFoundations.ChowCycleSpecs.flatInverseImagePureType.{u}

def chowPushExistsType : Prop :=
  _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.chowPushExistsType.{u}

def inverseImageMultiplicityType : Prop :=
  _root_.Specs.SchemeFoundations.FlatPullbackOnChow.inverseImageMultiplicityType.{u}

def chowPullbackType : Prop :=
  _root_.Specs.SchemeFoundations.FlatPullbackOnChow.chowPullbackType.{u}

def cycleBaseChangeType : Prop :=
  _root_.Specs.SchemeFoundations.ProperFlatChowBaseChange.cycleBaseChangeType.{u}

def chowBaseChangeType : Prop :=
  _root_.Specs.SchemeFoundations.ProperFlatChowBaseChange.chowBaseChangeType.{u}

def ChowQType := ∀ (X : Scheme.{u}) [IsNoetherian X], ℤ → Type u

def rationalMapType := ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B],
  (A →+ B) → (ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] B)

def pushSingleType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (r : ℤ) (x : CyclePoint X r),
    properPush f r (Finsupp.single x 1) = pushGenerator f x

def rationalBaseChangeType : Prop :=
  ∀ {k : Type u} [Field k] {X Y X' Y' : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) (g : Y' ⟶ Y) [IsProper f] [Flat g]
    [LocallyOfFiniteType g] [QuasiCompact g]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (sq : IsPullback g' f' f g),
    letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
    letI := noetherianSource p
    letI := noetherianSource f
    letI := noetherianSource g
    letI := noetherianSource f'
    ∀ (e : ℕ) (he : PureRelativeDimension g e),
      ∃ he' : PureRelativeDimension g' e, ∀ r : ℤ,
        ∃ (P : Chow X r →+ Chow Y r)
          (P' : Chow X' (r + (e : ℤ)) →+ Chow Y' (r + (e : ℤ)))
          (hg : PreservesRelations g r e he)
          (hg' : PreservesRelations g' r e he'),
          LiftsProperPush f r P ∧ LiftsProperPush f' (r + (e : ℤ)) P' ∧
            (quotientPull g r e he hg).comp P =
              P'.comp (quotientPull g' r e he' hg') ∧
            (rationalMap (quotientPull g r e he hg)).comp (rationalMap P) =
              (rationalMap P').comp (rationalMap (quotientPull g' r e he' hg'))

end Specs.GeoVolumeTwo.Cycles
