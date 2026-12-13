import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Cycles
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.FieldTheory.PurelyInseparable.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)
open Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)
open scoped AlgebraicGeometry

universe u
noncomputable section
namespace GeoVolumeTwo.MotChowDescent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X Y : Scheme.{u}}

def extendCycles [IsNoetherian Y] (f : Y ⟶ X) (r : ℤ) : Cycles X r →+ Cycles Y r :=
  Finsupp.liftAddHom fun x => zmultiplesHom _
    (closedCycle r (inverseImageClosure f x.val).subschemeι)

structure Pull [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X) (r : ℤ) where
  integral : Chow X r →+ Chow Y r
  lifts : integral.comp (QuotientAddGroup.mk' (RationalEquivalence X r)) =
    (QuotientAddGroup.mk' (RationalEquivalence Y r)).comp (extendCycles f r)

abbrev Pull.map [IsNoetherian X] [IsNoetherian Y] {f : Y ⟶ X} {r : ℤ}
    (P : Pull f r) := rationalMap P.integral

variable (p : X ⟶ Spec (.of k))
abbrev specMap (k L : Type u) [Field k] [Field L] [Algebra k L] :=
  Spec.map (CommRingCat.ofHom (algebraMap k L))
abbrev stage (L : Type u) [Field L] [Algebra k L] := pullback p (specMap k L)
abbrev proj (L : Type u) [Field L] [Algebra k L] := pullback.fst p (specMap k L)

instance stageNoeth [LocallyOfFiniteType p] [QuasiCompact p]
    (L : Type u) [Field L] [Algebra k L] : IsNoetherian (stage p L) :=
  noetherianSource (pullback.snd p (specMap k L))

def change {L M : Type u} [Field L] [Field M] [Algebra k L] [Algebra k M]
    (i : L →ₐ[k] M) : stage p M ⟶ stage p L :=
  pullback.lift (proj p M)
    (pullback.snd p (specMap k M) ≫ Spec.map (CommRingCat.ofHom i.toRingHom)) (by
      rw [Category.assoc, show proj p M ≫ p = _ from pullback.condition]
      congr 1
      unfold specMap
      rw [← Spec.map_comp]
      congr 1
      ext x
      exact (i.commutes x).symm)

abbrev Index (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  {E : IntermediateField k K // FiniteDimensional k E}

instance (E : Index k K) : FiniteDimensional k E.val := E.property

variable [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X]

/-- The maps in the finite extension system, including the cocone to K. -/
structure Diagram (K : Type u) [Field K] [Algebra k K] (r : ℤ) where
  base : Pull (proj p K) r
  finite : ∀ E : Index k K, Pull (proj p E.val) r
  toClosure : ∀ E : Index k K, Pull (change p E.val.val) r
  transition : ∀ (E F : Index k K) (h : E.val ≤ F.val),
    Pull (change p (IntermediateField.inclusion h)) r
  action : ∀ σ : K ≃ₐ[k] K, Pull (change p σ.toAlgHom) r

variable {p} {r : ℤ}

/-- Compatibility and injectivity identify the finite stages with nested subspaces.
Together with exhaustion this is the filtered union description of the colimit. -/
structure Continuity (D : Diagram p K r) : Prop where
  inject : ∀ E, Function.Injective (D.toClosure E).map
  triangle : ∀ E x, (D.toClosure E).map ((D.finite E).map x) = D.base.map x
  compat : ∀ E F h x,
    (D.toClosure F).map ((D.transition E F h).map x) = (D.toClosure E).map x
  cycles : ∀ c : Cycles (stage p K) r, ∃ (E : Index k K) (a : Cycles (stage p E.val) r),
    extendCycles (change p E.val.val) r a = c
  relations : ∀ (E : Index k K) (a : Cycles (stage p E.val) r),
    extendCycles (change p E.val.val) r a ∈ RationalEquivalence (stage p K) r →
    ∃ (F : Index k K) (h : E.val ≤ F.val),
      extendCycles (change p (IntermediateField.inclusion h)) r a ∈
        RationalEquivalence (stage p F.val) r
  exhaustive : ∀ y, ∃ E x, (D.toClosure E).map x = y

structure Transfer (D : Diagram p K r) (E : Index k K) where
  proper : IsProper (proj p E.val)
  push : Chow (stage p E.val) r →+ Chow X r
  lifts : letI := proper
          LiftsProperPush (proj p E.val) r push
  degree : ∀ x, rationalMap push ((D.finite E).map x) = (Module.finrank k E.val : ℚ) • x
  conjugate : (E.val →ₐ[k] K) → (K ≃ₐ[k] K)
  extendsEmbedding : ∀ i x, conjugate i x.val = i x
  trace : ∀ y, D.base.map (rationalMap push y) =
    (Field.finInsepDegree k E.val : ℚ) •
      ∑ᶠ i, (D.action (conjugate i)).map ((D.toClosure E).map y)

def Fixed (D : Diagram p K r) (y : ChowQ (stage p K) r) :=
  ∀ σ, (D.action σ).map y = y

def Descent (D : Diagram p K r) : Prop :=
  Function.Injective D.base.map ∧ ∀ y, y ∈ LinearMap.range D.base.map ↔ Fixed D y

end GeoVolumeTwo.MotChowDescent

namespace Specs.GeoVolumeTwo.MotChowDescent
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.MotChowDescent

def descentType : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosure k K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p],
    letI := noetherianSource p
    ∀ r : ℤ, ∃ D : Diagram p K r, Continuity D ∧
      (∀ E, Nonempty (Transfer D E)) ∧ Descent D

def operationsType : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosure k K]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [LocallyOfFiniteType q] [QuasiCompact q]
    (f : X ⟶ Y) (g : stage p K ⟶ stage q K)
    (_ : IsPullback (proj p K) g f (proj q K)) (_ : f ≫ q = p)
    (_ : g ≫ pullback.snd q (specMap k K) = pullback.snd p (specMap k K)),
    letI := noetherianSource p
    letI := noetherianSource q
    ∀ (r : ℤ) (B : Pull (proj q K) r),
    (∀ [IsProper f] [IsProper g] (A : Pull (proj p K) r),
      ∃ (P : Chow X r →+ Chow Y r) (Q : Chow (stage p K) r →+ Chow (stage q K) r),
        LiftsProperPush f r P ∧ LiftsProperPush g r Q ∧
        B.map.comp (rationalMap P) = (rationalMap Q).comp A.map) ∧
    (∀ [Flat f] [Flat g] (e : ℕ) (h : PureRelativeDimension f e)
        (A : Pull (proj p K) (r + (e : ℤ))),
      ∃ (h' : PureRelativeDimension g e) (a : PreservesRelations f r e h)
        (b : PreservesRelations g r e h'),
        A.map.comp (rationalMap (quotientPull f r e h a)) =
          (rationalMap (quotientPull g r e h' b)).comp B.map)

end Specs.GeoVolumeTwo.MotChowDescent
