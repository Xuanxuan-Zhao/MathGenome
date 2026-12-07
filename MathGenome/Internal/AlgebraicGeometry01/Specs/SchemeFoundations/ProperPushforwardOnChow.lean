import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves
import Mathlib.RingTheory.Norm.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace SchemeFoundations.Specs.ProperPushforwardOnChow

open ChowCycleSpecs
open DivisorSpecs
open IntegralCurves (genericStalkMap)

noncomputable section
set_option backward.isDefEq.respectTransparency false

instance chowAddCommGroup (X : Scheme.{u}) [IsNoetherian X] (r : ℤ) :
    AddCommGroup (Chow X r) :=
  inferInstanceAs (AddCommGroup (Cycles X r ⧸ RationalEquivalence X r))

theorem noetherianOfFiniteType {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] : IsNoetherian X where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p

/-- A map of Chow groups lifts the prescribed proper pushforward on cycles. -/
def LiftsProperPush {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (r : ℤ) (F : Chow X r →+ Chow Y r) : Prop :=
  F.comp (QuotientAddGroup.mk' (RationalEquivalence X r)) =
    (QuotientAddGroup.mk' (RationalEquivalence Y r)).comp (properPush f r)

def properPushIdType : Prop :=
  ∀ (X : Scheme.{u}) (r : ℤ), properPush (𝟙 X) r = AddMonoidHom.id _

def properPushCompType : Prop :=
  ∀ {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g] (r : ℤ),
    properPush (f ≫ g) r = (properPush g r).comp (properPush f r)

def properPushPreservesType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsProper f] (r : ℤ),
    letI : IsNoetherian X := noetherianOfFiniteType (f ≫ p)
    letI : IsNoetherian Y := noetherianOfFiniteType p
    Set.MapsTo (properPush f r) (RationalEquivalence X r) (RationalEquivalence Y r)

def chowPushExistsType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsProper f] (r : ℤ),
    letI : IsNoetherian X := noetherianOfFiniteType (f ≫ p)
    letI : IsNoetherian Y := noetherianOfFiniteType p
    ∃! F : Chow X r →+ Chow Y r, LiftsProperPush f r F

def chowPushIdType : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (r : ℤ),
    LiftsProperPush (𝟙 X) r (AddMonoidHom.id (Chow X r))

def chowPushCompType : Prop :=
  ∀ {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g] (r : ℤ),
    letI : IsNoetherian X := noetherianOfFiniteType ((f ≫ g) ≫ p)
    letI : IsNoetherian Y := noetherianOfFiniteType (g ≫ p)
    letI : IsNoetherian Z := noetherianOfFiniteType p
    ∀ (F : Chow X r →+ Chow Y r) (G : Chow Y r →+ Chow Z r),
      LiftsProperPush f r F → LiftsProperPush g r G → LiftsProperPush (f ≫ g) r (G.comp F)

attribute [local instance] specializationOrder

/-- An equidimensional proper dominant map of integral schemes is finite on
a neighbourhood of each codimension-one point of the target. -/
def finiteNearCodimensionOneType : Prop :=
  ∀ {k : Type u} [Field k] {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : V ⟶ W) [IsProper f] [IsDominant f],
    topologicalKrullDim V = topologicalKrullDim W →
    ∀ y : W, Order.coheight y = 1 → ∃ U : W.Opens, y ∈ U ∧ IsFinite (f ∣_ U)

/-- The length-defined principal cycle pushes to the divisor of the field norm. -/
def pushPrincipalNormType : Prop := by
  classical
  exact ∀ {k : Type u} [Field k] {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : V ⟶ W) [IsProper f] [IsDominant f],
    topologicalKrullDim V = topologicalKrullDim W →
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
    letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
    letI : Algebra W.functionField V.functionField := (genericStalkMap f).hom.toAlgebra
    Module.Finite W.functionField V.functionField ∧
      ∀ (a : V.functionFieldˣ) (D : WeilDiv V),
        (∀ x, D.val x = Scheme.ord a.val x) →
        ∀ y, AlgebraicCycle.map f pointDim pointDim D.val y =
          Scheme.ord (Algebra.norm W.functionField a.val) y

/-- The generic fibre in the relative-dimension-one case is an integral proper
curve. Its principal degree is the only possible coefficient of the pushforward. -/
def pushPrincipalGenericDegreeType : Prop := by
  classical
  exact ∀ {k : Type u} [Field k] {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : V ⟶ W) [IsProper f] [IsDominant f] (d : ℕ),
    topologicalKrullDim W = (d : WithBot ℕ∞) →
    topologicalKrullDim V = ((d + 1 : ℕ) : WithBot ℕ∞) →
    let η := genericPoint W
    let C := f.fiber η
    let q := f.fiberToSpecResidueField η
    let i := f.fiberι η
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
    letI : IsLocallyNoetherian C := by
      letI : LocallyOfFiniteType q := AlgebraicGeometry.instLocallyOfFiniteTypeSndScheme
        f (W.fromSpecResidueField η)
      exact LocallyOfFiniteType.isLocallyNoetherian q
    ∃ (_ : IsIntegral C) (_ : IsDominant i),
      topologicalKrullDim C = 1 ∧
      ∀ (a : V.functionFieldˣ) (D : WeilDiv V),
        (∀ x, D.val x = Scheme.ord a.val x) →
        let b := Units.map (genericStalkMap i).hom.toMonoidHom a
        (AlgebraicCycle.map f pointDim pointDim D.val η =
          ∑ᶠ z : C, (q.residueDegree z : ℤ) * Scheme.ord b.val z) ∧
        (∀ y, y ≠ η → AlgebraicCycle.map f pointDim pointDim D.val y = 0) ∧
        AlgebraicCycle.map f pointDim pointDim D.val = 0

/-- All divisor components drop dimension when the relative dimension exceeds one. -/
def pushPrincipalLargeDropType : Prop := by
  classical
  exact ∀ {k : Type u} [Field k] {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : V ⟶ W) [IsProper f] [IsDominant f] (d e : ℕ),
    topologicalKrullDim W = (d : WithBot ℕ∞) →
    topologicalKrullDim V = (e : WithBot ℕ∞) → d + 1 < e →
    ∀ D : WeilDiv V, AlgebraicCycle.map f pointDim pointDim D.val = 0

end

end SchemeFoundations.Specs.ProperPushforwardOnChow
