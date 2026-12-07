import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackOnChow

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ChowFirstChernAction

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow
  (LiftsProperPush noetherianOfFiniteType)
open FlatPullbackOnChow (PreservesRelations quotientPull)

noncomputable section

variable {X Y Z : Scheme.{u}}

/-- A nonzero rational section of an invertible module on an integral scheme. -/
def RationalSection [IsIntegral X] (M : X.Modules) :=
  {s : _root_.SchemeFoundations.LineBundleSpecs.ModuleStalk M (genericPoint X) // s ≠ 0}

/-- Local equations are the coefficients of the generic section in regular local frames. -/
def IsSectionDivisor [IsIntegral X] {M : X.Modules} (s : RationalSection M)
    (D : CartierDiv X) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (hη : genericPoint X ∈ U)
    (t : Section M U) (_ : IsIso (sectionMap t)) (a : X.functionFieldˣ),
    s.val = (a : X.functionField) • germ (genericPoint X) hη t ∧ HasEquation D U a

/-- The associated Weil divisor uses the length order in the actual local ring. -/
def IsDivisorCycle [IsIntegral X] [IsLocallyNoetherian X] (D : CartierDiv X)
    (W : WeilDiv X) : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U → ∀ g : X.functionFieldˣ, HasEquation D U g →
    W.val x = Scheme.ord g.val x

def cycleClass [IsNoetherian X] (r : ℤ) : Cycles X r →+ Chow X r :=
  QuotientAddGroup.mk' (RationalEquivalence X r)

def rationalSectionExistsType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (L : LineBundle X), Nonempty (RationalSection L.val)

def sectionDivisorExistsType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (L : LineBundle X) (s : RationalSection L.val),
    ∃! D : CartierDiv X, IsSectionDivisor s D

def divisorCycleExistsType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (D : CartierDiv X),
    ∃! W : WeilDiv X, IsDivisorCycle D W

def sectionChangeType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (L : LineBundle X) (s t : RationalSection L.val) (a : X.functionFieldˣ),
    t.val = (a : X.functionField) • s.val →
    ∀ (D E : CartierDiv X) (W V : WeilDiv X),
      IsSectionDivisor s D → IsSectionDivisor t E →
      IsDivisorCycle D W → IsDivisorCycle E V →
      weilCoefficient (V - W) = Scheme.ord a.val

/-- On a generator with closed integral support, the map takes the class of the
divisor of any nonzero rational section of the restricted line bundle. -/
def IsChernOnCycles [IsNoetherian X] (L : LineBundle X) (r : ℤ)
    (C : Cycles X r →+ Chow X (r - 1)) : Prop :=
  ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (h : HasDimension (pointDim (i (genericPoint Z))) r),
    letI := LocallyOfFiniteType.isLocallyNoetherian i
    ∀ (s : RationalSection ((Scheme.Modules.pullback i).obj L.val))
      (D : CartierDiv Z) (W : WeilDiv Z),
      IsSectionDivisor s D → IsDivisorCycle D W →
      C (Finsupp.single ⟨i (genericPoint Z), h⟩ 1) =
        cycleClass (r - 1) (principalImage (r - 1) i W)

def chernOnCyclesExistsType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p],
    letI := noetherianOfFiniteType p
    ∀ (L : LineBundle X) (r : ℤ), ∃! C, IsChernOnCycles L r C

def chernPreservesRelationsType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p],
    letI := noetherianOfFiniteType p
    ∀ (L : LineBundle X) (r : ℤ) (C : Cycles X r →+ Chow X (r - 1)),
      IsChernOnCycles L r C → RationalEquivalence X r ≤ C.ker

/-- The Chow operation is characterized by the formula on integral generators. -/
def IsChernAction [IsNoetherian X] (L : LineBundle X) (r : ℤ)
    (C : Chow X r →+ Chow X (r - 1)) : Prop :=
  IsChernOnCycles L r (C.comp (cycleClass r))

def chernActionExistsType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p],
    letI := noetherianOfFiniteType p
    ∀ (L : LineBundle X) (r : ℤ), ∃! C, IsChernAction L r C

def respectsIsomorphismType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p],
    letI := noetherianOfFiniteType p
    ∀ (L M : LineBundle X), Nonempty (L.val ≅ M.val) →
      ∀ (r : ℤ) (C E : Chow X r →+ Chow X (r - 1)),
        IsChernAction L r C → IsChernAction M r E → C = E

def tensorAdditivityType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p],
    letI := noetherianOfFiniteType p
    ∀ (L M N : LineBundle X), Nonempty (N.val ≅ tensor L.val M.val) →
      ∀ (r : ℤ) (C E F : Chow X r →+ Chow X (r - 1)),
        IsChernAction L r C → IsChernAction M r E → IsChernAction N r F →
        F = C + E

/-- The projection formula with cycle input, before imposing rational
equivalence on that input. -/
def properCycleProjectionType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : X ⟶ Y) [IsProper f],
    letI := noetherianOfFiniteType p
    letI := noetherianOfFiniteType (f ≫ p)
    ∀ (L : LineBundle Y) (M : LineBundle X),
      Nonempty (M.val ≅ (Scheme.Modules.pullback f).obj L.val) →
      ∀ (r : ℤ) (C : Cycles Y r →+ Chow Y (r - 1))
        (E : Cycles X r →+ Chow X (r - 1))
        (P : Chow X (r - 1) →+ Chow Y (r - 1)),
        IsChernOnCycles L r C → IsChernOnCycles M r E → LiftsProperPush f (r - 1) P →
        P.comp E = C.comp (properPush f r)

def properProjectionType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : X ⟶ Y) [IsProper f],
    letI := noetherianOfFiniteType p
    letI := noetherianOfFiniteType (f ≫ p)
    ∀ (L : LineBundle Y) (M : LineBundle X),
      Nonempty (M.val ≅ (Scheme.Modules.pullback f).obj L.val) →
      ∀ (r : ℤ) (C : Chow Y r →+ Chow Y (r - 1))
        (E : Chow X r →+ Chow X (r - 1))
        (P : Chow X r →+ Chow Y r) (Q : Chow X (r - 1) →+ Chow Y (r - 1)),
        IsChernAction L r C → IsChernAction M r E →
        LiftsProperPush f r P → LiftsProperPush f (r - 1) Q → Q.comp E = C.comp P

def flatCompatibilityType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : X ⟶ Y)
    [Flat f] [LocallyOfFiniteType f] [QuasiCompact f] (e : ℕ)
    (he : PureRelativeDimension f e),
    letI := CartierRestrictionOfCycles.noetherianSource p
    letI := CartierRestrictionOfCycles.noetherianSource f
    ∀ (L : LineBundle Y) (M : LineBundle X),
      Nonempty (M.val ≅ (Scheme.Modules.pullback f).obj L.val) →
      ∀ (r : ℤ) (C : Chow Y r →+ Chow Y (r - 1))
        (E : Chow X (r + (e : ℤ)) →+ Chow X (r + (e : ℤ) - 1))
        (hr : PreservesRelations f r e he) (hs : PreservesRelations f (r - 1) e he),
        IsChernAction L r C → IsChernAction M (r + (e : ℤ)) E →
        ∀ a : Chow Y r,
          E (quotientPull f r e he hr a) =
            cast (congrArg (Chow X) (show r - 1 + (e : ℤ) = r + (e : ℤ) - 1 by omega))
              (quotientPull f (r - 1) e he hs (C a))

end

end Specs.SchemeFoundations.ChowFirstChernAction
