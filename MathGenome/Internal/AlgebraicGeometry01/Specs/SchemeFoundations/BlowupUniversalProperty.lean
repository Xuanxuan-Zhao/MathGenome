import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupOfIdeal
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The universal property and flat base change of the blowup in SUR04. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.BlowupOfIdeal
open SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open Specs.SchemeFoundations.RelativeProj (Gluing SectionMap)

universe u

namespace Specs.SchemeFoundations.BlowupUniversalProperty

/-- The extension of the center's ideal to the blowup is locally generated
by a nonzerodivisor, the effective Cartier condition on arbitrary schemes. -/
def ExceptionalCartierStatement : Prop :=
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData),
    IsEffectiveCartier (imageIdeal I (blowup X I).hom)

/-- The blowup is terminal among schemes over the base whose image ideal
defines an effective Cartier divisor. -/
def UniversalPropertyStatement : Prop :=
  ∀ {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X),
    IsEffectiveCartier (imageIdeal I f) →
      ∃! g : Y ⟶ (blowup X I).left, g ≫ (blowup X I).hom = f

/-- The projection restricted over the open complement of the center is an isomorphism. -/
def OffCenterStatement : Prop :=
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData),
    IsIso ((blowup X I).hom ∣_ I.support.compl)

/-- The comparison is induced by coefficientwise pullback of Rees sections
and makes the two blowup projections into a pullback square. -/
def FlatBaseChangeStatement : Prop :=
  ∀ {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) [Flat f],
    ∃ (M : ReesModel I) (N : ReesModel (imageIdeal I f))
      (a : SectionMap f M.algebra N.algebra)
      (G : Gluing M.algebra (blowup X I))
      (H : Gluing N.algebra (blowup Y (imageIdeal I f))),
      (∀ U b, N.polynomial (f ⁻¹ᵁ U) (a.app U b) =
        (M.polynomial U b).map (f.app U).hom) ∧
      a.IsAffineTensor ∧
      ∃! g : (blowup Y (imageIdeal I f)).left ⟶ (blowup X I).left,
        Specs.SchemeFoundations.RelativeProj.IsComparison a G H g ∧
        IsPullback g (blowup Y (imageIdeal I f)).hom (blowup X I).hom f

/-- The zero ideal gives the empty blowup, the unit ideal gives an isomorphism,
and a blowup of an empty scheme is empty. -/
def BoundaryCasesStatement : Prop :=
  (∀ (X : Scheme.{u}), IsEmpty (blowup X ⊥).left) ∧
  (∀ (X : Scheme.{u}), IsIso (blowup X ⊤).hom) ∧
  (∀ (X : Scheme.{u}) [IsEmpty X] (I : X.IdealSheafData), IsEmpty (blowup X I).left)

end Specs.SchemeFoundations.BlowupUniversalProperty
