import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierRestrictionOfCycles

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.FlatPullbackOnChow

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.DivisorSpecs
open CartierRestrictionOfCycles (noetherianSource)

noncomputable section

instance chowAddCommGroup (X : Scheme.{u}) [IsNoetherian X] (r : ℤ) :
    AddCommGroup (Chow X r) :=
  inferInstanceAs (AddCommGroup (Cycles X r ⧸ RationalEquivalence X r))

/-- A generic point of the scheme-theoretic inverse image of an integral
closed subscheme lies over its generic point. -/
def inverseImageDominatesType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (y : Y)
    (z : (inverseImageClosure f y).subscheme),
    z ∈ genericPoints (inverseImageClosure f y).subscheme →
    f ((inverseImageClosure f y).subschemeι z) = y

/-- Use the length of the inverse image scheme's actual local ring as the
coefficient of a generic point of the inverse image. -/
def inverseImageMultiplicityType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ (r : ℤ) (y : CyclePoint Y r)
      (z : (inverseImageClosure f y.1).subscheme)
      (_ : z ∈ genericPoints (inverseImageClosure f y.1).subscheme),
      let I := inverseImageClosure f y.1
      let S := I.subscheme.presheaf.stalk z
      IsFiniteLength S S ∧
        ∃ h : HasDimension (pointDim (I.subschemeι z)) (r + (e : ℤ)),
          flatPull f r e he (Finsupp.single y 1) ⟨I.subschemeι z, h⟩ =
            ((Module.length S S).toNat : ℤ)

/-- Pullback of the top cycle of a closed subscheme uses its full ideal sheaf. -/
def fundamentalCyclePullbackType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ (I : Y.IdealSheafData) (r : ℤ), topologicalKrullDim I.subscheme ≤ dimBound r →
      flatPull f r e he (closedCycle r I.subschemeι) =
        closedCycle (r + (e : ℤ)) (I.comap f).subschemeι

def principalPullbackType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z]
      (r : ℤ), HasDimension (topologicalKrullDim Z) (r + 1) →
      letI := LocallyOfFiniteType.isLocallyNoetherian i
      ∀ D ∈ PrincipalWeil Z,
        flatPull f r e he (principalImage r i D) ∈ RationalEquivalence X (r + (e : ℤ))

/-- The condition for the prescribed homomorphism to factor through the two
quotients by rational equivalence. -/
def PreservesRelations {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] (r : ℤ) (e : ℕ) (he : PureRelativeDimension f e) : Prop :=
  RationalEquivalence Y r ≤
    (RationalEquivalence X (r + (e : ℤ))).comap (flatPull f r e he)

/-- The factorization through the Chow quotient, constructed from preservation
of rational equivalence. -/
def quotientPull {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] (r : ℤ) (e : ℕ) (he : PureRelativeDimension f e)
    (h : PreservesRelations f r e he) : Chow Y r →+ Chow X (r + (e : ℤ)) :=
  QuotientAddGroup.map _ _ (flatPull f r e he) h

def preservesRelationsType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ r : ℤ, PreservesRelations f r e he

def chowPullbackType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ r : ℤ, ∃! F : Chow Y r →+ Chow X (r + (e : ℤ)),
      ∀ c : Cycles Y r,
        F (QuotientAddGroup.mk' (RationalEquivalence Y r) c) =
          QuotientAddGroup.mk' (RationalEquivalence X (r + (e : ℤ))) (flatPull f r e he c)

def pureRelativeDimensionCompType : Prop :=
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (g : Y ⟶ Z) [Flat g] [LocallyOfFiniteType g] [QuasiCompact g]
    (e d : ℕ), PureRelativeDimension f e → PureRelativeDimension g d →
      PureRelativeDimension (f ≫ g) (d + e)

def cyclePullbackCompType : Prop :=
  ∀ {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (g : Y ⟶ Z) [Flat g] [LocallyOfFiniteType g] [QuasiCompact g]
    (e d : ℕ) (he : PureRelativeDimension f e) (hd : PureRelativeDimension g d)
    (hcomp : PureRelativeDimension (f ≫ g) (d + e)),
    letI := noetherianSource p
    letI := noetherianSource g
    letI := noetherianSource f
    ∀ (r : ℤ) (c : Cycles Z r),
      cast (congrArg (Cycles X) (show r + (↑(d + e) : ℤ) = (r + (d : ℤ)) + (e : ℤ) by omega))
        (flatPull (f ≫ g) r (d + e) hcomp c) =
          flatPull f (r + (d : ℤ)) e he (flatPull g r d hd c)

def chowPullbackCompType : Prop :=
  ∀ {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (g : Y ⟶ Z) [Flat g] [LocallyOfFiniteType g] [QuasiCompact g]
    (e d : ℕ) (he : PureRelativeDimension f e) (hd : PureRelativeDimension g d)
    (hcomp : PureRelativeDimension (f ≫ g) (d + e)),
    letI := noetherianSource p
    letI := noetherianSource g
    letI := noetherianSource f
    ∀ (r : ℤ) (hf : PreservesRelations f (r + (d : ℤ)) e he)
      (hg : PreservesRelations g r d hd)
      (hfg : PreservesRelations (f ≫ g) r (d + e) hcomp) (c : Chow Z r),
      cast (congrArg (Chow X) (show r + (↑(d + e) : ℤ) = (r + (d : ℤ)) + (e : ℤ) by omega))
        (quotientPull (f ≫ g) r (d + e) hcomp hfg c) =
          quotientPull f (r + (d : ℤ)) e he hf (quotientPull g r d hd hg c)

end
end Specs.SchemeFoundations.FlatPullbackOnChow
