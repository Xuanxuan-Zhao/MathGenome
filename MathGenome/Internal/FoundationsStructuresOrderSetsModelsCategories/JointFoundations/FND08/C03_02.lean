import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_02
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Limits

open CategoryTheory CategoryTheory.Limits
namespace JointFoundations.FND08
universe u v w z i j

theorem leftFromUniversal : Specs.JointFoundations.FND08.leftFromUniversal.{u,v,w,z} := by
  intro A _ B _ U L η h
  let e (X : A) (Y : B) : (L X ⟶ Y) ≃ (X ⟶ U.obj Y) :=
    Equiv.ofBijective (fun f => η X ≫ U.map f)
      ((Function.bijective_iff_existsUnique _).mpr (h X Y))
  have he : ∀ X Y Y' (g : Y ⟶ Y') (f : L X ⟶ Y),
      e X Y' (f ≫ g) = e X Y f ≫ U.map g := by
    intro X Y Y' g f
    change η X ≫ U.map (f ≫ g) = (η X ≫ U.map f) ≫ U.map g
    rw [U.map_comp, Category.assoc]
  refine ⟨_, Adjunction.adjunctionOfEquivLeft e he, fun X => ?_⟩
  change (⟨L X, η X ≫ U.map (𝟙 (L X))⟩ : Σ Y, X ⟶ U.obj Y) = _
  rw [U.map_id, Category.comp_id]

theorem rightFromUniversal : Specs.JointFoundations.FND08.rightFromUniversal.{u,v,w,z} := by
  intro A _ B _ F R ε h
  let d (X : A) (Y : B) : (X ⟶ R Y) ≃ (F.obj X ⟶ Y) :=
    Equiv.ofBijective (fun f => F.map f ≫ ε Y)
      ((Function.bijective_iff_existsUnique _).mpr (h X Y))
  have he : ∀ X' X Y (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      (d X' Y).symm (F.map f ≫ g) = f ≫ (d X Y).symm g := by
    intro X' X Y f g
    rw [Equiv.symm_apply_eq]
    change F.map f ≫ g = F.map (f ≫ (d X Y).symm g) ≫ ε Y
    rw [F.map_comp, Category.assoc]
    exact congrArg (F.map f ≫ ·) ((d X Y).apply_symm_apply g).symm
  refine ⟨_, Adjunction.adjunctionOfEquivRight (fun X Y => (d X Y).symm) he, fun Y => ?_⟩
  change (⟨R Y, F.map (𝟙 (R Y)) ≫ ε Y⟩ : Σ X, F.obj X ⟶ Y) = _
  rw [F.map_id, Category.id_comp]

theorem universalOfAdjunction : Specs.JointFoundations.FND08.universalOfAdjunction.{u,v,w,z} := by
  intro A _ B _ F U a
  exact ⟨fun X Y g => (a.homEquiv X Y).bijective.existsUnique g,
    fun X Y g => (a.homEquiv X Y).symm.bijective.existsUnique g⟩

theorem adjointMapsDetermined : Specs.JointFoundations.FND08.adjointMapsDetermined.{u,v,w,z} := by
  intro A _ B _ F U a
  constructor
  · intro X X' f g
    have hf : a.unit.app X ≫ U.map (F.map f) = f ≫ a.unit.app X' :=
      (a.unit.naturality f).symm
    rw [← hf]
    exact (a.homEquiv X (F.obj X')).injective.eq_iff
  · intro Y Y' f g
    have hf : F.map (U.map f) ≫ a.counit.app Y' = a.counit.app Y ≫ f :=
      a.counit.naturality f
    rw [← hf]
    exact (a.homEquiv (U.obj Y) Y').symm.injective.eq_iff

theorem adjointComparisons : Specs.JointFoundations.FND08.adjointComparisons.{u,v,w,z} := by
  intro A _ B _ F U a
  exact ⟨fun _ b => ⟨a.leftAdjointUniq b, a.unit_leftAdjointUniq_hom_app b⟩,
    fun _ b => ⟨a.rightAdjointUniq b, a.rightAdjointUniq_hom_app_counit b⟩⟩

theorem adjointPreservation : Specs.JointFoundations.FND08.adjointPreservation.{u,v,w,z,i,j} := by
  intro A _ B _ F U a J _
  let : PreservesLimitsOfSize.{j,i} U := a.rightAdjoint_preservesLimits
  let : PreservesColimitsOfSize.{j,i} F := a.leftAdjoint_preservesColimits
  exact ⟨fun D => inferInstanceAs (PreservesLimit D U),
    fun D => inferInstanceAs (PreservesColimit D F)⟩

end JointFoundations.FND08
