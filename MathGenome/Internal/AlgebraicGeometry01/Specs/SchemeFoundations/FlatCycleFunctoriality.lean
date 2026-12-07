import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierRestrictionOfCycles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.FlatCycleFunctoriality

open _root_.SchemeFoundations.ChowCycleSpecs
open CartierRestrictionOfCycles (noetherianSource)

noncomputable section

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

/-- It suffices to bound the dimensions of the closures of the component generic points. -/
def dimensionLeOfGenericType : Prop :=
  ∀ {W : Scheme.{u}} (n : WithBot ℕ∞),
    (∀ x ∈ genericPoints W, pointDim x ≤ n) → topologicalKrullDim W ≤ n

def genericMapsToGenericType : Prop :=
  ∀ {W V : Scheme.{u}} (p : W ⟶ V),
    GeneralizingMap p → ∀ x : W, x ∈ genericPoints W → p x ∈ genericPoints V

def asFiberGenericType : Prop :=
  ∀ {W V : Scheme.{u}} (p : W ⟶ V) (x : W),
    x ∈ genericPoints W → p.asFiber x ∈ genericPoints (p.fiber (p x))

def pureRelativeDimensionOfPreimmersionBaseChangeType : Prop :=
  ∀ {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {i : Y ⟶ Z}
    [IsPreimmersion i], IsPullback a b f i →
    ∀ e : ℕ, PureRelativeDimension f e → PureRelativeDimension b e

end
end Specs.SchemeFoundations.FlatCycleFunctoriality
