import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LocaleAdjunction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.PointTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.D02_01

open CategoryTheory TopologicalSpace
universe u
namespace JointFoundations.FND07.LocaleAdjunction
open Frames PointTopology
open Specs.JointFoundations.FND07.PointTopology (pointTopology)
attribute [local instance] pointTopology
noncomputable section

abbrev pt : Locale.{u} ⥤ TopCat.{u} := Specs.JointFoundations.FND07.LocaleAdjunction.pt

theorem pointAction {L M : Locale.{u}} (f : L ⟶ M) (p : Point L) (a : M) :
    (id (α := Point M) (pt.map f p)) a ↔ p (f.unop.hom a) := Iff.rfl

def evaluation (X : TopCat.{u}) (x : X) : Point (Opens X) where
  toFun U := x ∈ U
  map_top' := rfl
  map_inf' _ _ := rfl
  map_sSup' S := by
    apply propext
    rw [Opens.mem_sSup, sSup_Prop_eq, Set.exists_mem_image]

def neighborhoods (X : TopCat.{u}) : X ⟶ pt.obj (omega.obj X) :=
  TopCat.ofHom (X := X) (Y := Point (Opens X))
    ⟨evaluation X, by
      apply continuous_generateFrom_iff.mpr
      rintro _ ⟨U, rfl⟩
      exact U.isOpen⟩

/-- Bundle the evaluation opens so that membership computes definitionally. -/
def sigmaFrame (L : Locale.{u}) : FrameHom L (Opens (Point L)) :=
  (sigmaSurjection L).choose.copy
    (fun a => ⟨sigma a, (sigmaOpen _).mpr ⟨a, rfl⟩⟩)
    (funext fun a => Opens.ext ((sigmaSurjection L).choose_spec.2 a).symm)

def adjunction : omega.{u} ⊣ pt where
  unit := { app := neighborhoods, naturality := fun _ _ _ => rfl }
  counit := { app := fun L => (Frm.ofHom (sigmaFrame L)).op
              naturality := fun _ _ _ => rfl }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

theorem spaceLocaleAdjunction :
    Specs.JointFoundations.FND07.LocaleAdjunction.spaceLocaleAdjunction.{u} :=
  ⟨adjunction, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ => rfl,
    fun _ _ _ => Iff.rfl, fun _ _ => rfl⟩

end
end JointFoundations.FND07.LocaleAdjunction
