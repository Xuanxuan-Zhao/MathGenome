import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-! Quillen's criterion for the canonical classifying-space fiber comparison. -/

noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite
open scoped CategoryTheory Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.QuillenBSpec

open TopologyModelSpec

/-- The comma arrows give a transformation from the constant functor at the marked
object to the forgetful functor followed by the original functor. -/
def commaTransformation {X Y : Type u} [SmallCategory X] [SmallCategory Y]
    (F : X ⥤ Y) (y : Y) :
    (Functor.const (StructuredArrow y F)).obj y ⟶ StructuredArrow.proj y F ⋙ F where
  app a := a.hom
  naturality _ := by simp

/-- The simplicial cylinder of the comma transformation, directed from the marked
object to the image of the underlying object. -/
def commaCylinder {X Y : Type u} [SmallCategory X] [SmallCategory Y]
    (F : X ⥤ Y) (y : Y) : nerve (StructuredArrow y F) ⊗ Δ[1] ⟶ nerve Y where
  app _ := ↾fun x ↦ ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone.functor.prod' x.1) ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (commaTransformation F y))
  naturality _ _ _ := rfl

/-- The canonical comparison is specified on the first projection and on the
reversed cylinder. The two realized cylinder projections determine its path
values for all points and all times. -/
def quillenB : Prop :=
  ∀ {X Y : Type u} [SmallCategory X] [SmallCategory Y] (F : X ⥤ Y),
    (∀ {y y' : Y} (h : y ⟶ y'),
      IsWeakEquivalence (classifyingSpace.map (StructuredArrow.map (T := F) h).toCatHom).hom) →
    ∀ y : Y,
      ∃ c : C(classifyingSpace.obj (Cat.of (StructuredArrow y F)),
        HomotopyFiber (classifyingSpace.map F.toCatHom).hom (classifyingVertex y)),
        IsWeakEquivalence c ∧
        (∀ x, (c x).val.1 = classifyingSpace.map (StructuredArrow.proj y F).toCatHom x) ∧
        ∀ z : realization.obj (nerve (StructuredArrow y F) ⊗ Δ[1]),
          (c (realization.map (fst (nerve (StructuredArrow y F)) Δ[1]) z)).val.2
            (unitInterval.symm ((SSet.stdSimplex.toTopObjIsoI.hom
              (realization.map (snd (nerve (StructuredArrow y F)) Δ[1]) z)).down)) =
            realization.map (commaCylinder F y) z

end KTheoryFoundations.QuillenBSpec
