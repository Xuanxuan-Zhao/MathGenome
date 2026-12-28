import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.GenericPoints
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LocaleAdjunction

open CategoryTheory TopologicalSpace
universe u
namespace JointFoundations.FND07.Recovery
open Frames LocaleAdjunction PointTopology
open Specs.JointFoundations.FND07.Recovery
open Specs.JointFoundations.FND07.PointTopology (pointTopology)
attribute [local instance] pointTopology
noncomputable section

theorem spatialOpens (X : TopCat.{u}) : spatialLocales (omega.obj X) :=
  opensSpatial X

theorem soberPoints (L : Locale.{u}) : soberSpaces (pt.obj L) :=
  pointsSober L

def restricted : opensFunctor spatialOpens.{u} ⊣ pointsFunctor soberPoints where
  unit := { app := fun X => ObjectProperty.homMk (adjunction.unit.app X.obj)
            naturality := fun _ _ _ => rfl }
  counit := { app := fun L => ObjectProperty.homMk (adjunction.counit.app L.obj)
              naturality := fun _ _ _ => rfl }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

theorem unitIso (X : SoberTop.{u}) : IsIso (restricted.unit.app X) := by
  apply (ObjectProperty.isIso_hom_iff _).mp
  apply (TopCat.isIso_iff_isHomeomorph _).mpr
  exact (neighborhoodHomeomorph X.obj).mpr X.property

/-- Injectivity makes sigma reflect order because it preserves binary meets. -/
def sigmaOrderIso (L : Locale.{u}) (h : Spatial L) : L ≃o Opens (Point L) := by
  have inj : Function.Injective (sigmaFrame L) := by
    intro a b e
    exact h (congrArg (fun U : Opens (Point L) => U.carrier) e)
  have surj : Function.Surjective (sigmaFrame L) := by
    intro U
    obtain ⟨a, ha⟩ := (sigmaOpen _).mp U.isOpen
    exact ⟨a, Opens.ext ha⟩
  refine { toEquiv := Equiv.ofBijective (sigmaFrame L) ⟨inj, surj⟩
           map_rel_iff' := ?_ }
  intro a b
  change sigmaFrame L a ≤ sigmaFrame L b ↔ a ≤ b
  rw [← inf_eq_left, ← map_inf, inj.eq_iff, inf_eq_left]

theorem counitIso (L : SpatialLoc.{u}) : IsIso (restricted.counit.app L) := by
  apply (ObjectProperty.isIso_hom_iff _).mp
  let e : L.obj.unop ≅ Frm.of (Opens (Point L.obj)) :=
    Frm.Iso.mk (sigmaOrderIso L.obj L.property)
  exact e.op.isIso_hom

theorem recovery : Specs.JointFoundations.FND07.Recovery.recovery.{u} := by
  let := unitIso.{u}
  let := counitIso.{u}
  exact ⟨spatialOpens, soberPoints, restricted, fun _ _ _ => Iff.rfl,
    fun _ _ => rfl, NatIso.isIso_of_isIso_app restricted.unit,
    NatIso.isIso_of_isIso_app restricted.counit, restricted.toEquivalence,
    rfl, rfl, HEq.rfl⟩

end
end JointFoundations.FND07.Recovery
