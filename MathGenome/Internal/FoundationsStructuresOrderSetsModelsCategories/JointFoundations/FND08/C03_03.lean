import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Tensor

noncomputable section
open CategoryTheory Specs.JointFoundations.FND08.FreeObjects
namespace JointFoundations.FND08.FreeObjects
universe u v w p

theorem words : Specs.JointFoundations.FND08.FreeObjects.words := by
  intro X
  exact ⟨fun _ _ => ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩,
    fun _ _ _ _ => Quot.sound FreeGroup.Red.Step.not,
    fun _ _ => rfl, fun _ => rfl, FreeGroup.closure_range_of X,
    fun _ _ => Subsingleton.elim _ _⟩

theorem groupRestriction : Specs.JointFoundations.FND08.FreeObjects.groupRestriction := by
  intro X G _
  exact ⟨FreeGroup.lift.symm, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

theorem groupAdjunction : Specs.JointFoundations.FND08.FreeObjects.groupAdjunction := by
  refine ⟨GrpCat.adj, ?_, fun _ _ _ _ => rfl⟩
  intro X G h x
  rw [GrpCat.adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem moduleAdjunction : Specs.JointFoundations.FND08.FreeObjects.moduleAdjunction := by
  intro R _
  refine ⟨ModuleCat.adj R, ?_, fun _ _ f x => ModuleCat.free_map_apply f x⟩
  intro X M h x
  rw [ModuleCat.adj_homEquiv]
  rfl

def curryBil (R : Type u) [CommRing R] (M : Type v) (N : Type w) (P : Type p)
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] :
    Bil R M N P ≃ (M →ₗ[R] N →ₗ[R] P) where
  toFun f := LinearMap.mk₂ R (fun m n => f.val (m,n))
    f.property.1 f.property.2.1 f.property.2.2.1 f.property.2.2.2
  invFun h := ⟨fun z => h z.1 z.2, by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tensorBijections : Specs.JointFoundations.FND08.FreeObjects.tensorBijections := by
  intro R _ M N P _ _ _ _ _ _
  let c := curryBil R M N P
  let e := (TensorProduct.lift.equiv (RingHom.id R) M N P).symm.toEquiv
  exact ⟨e.trans c.symm, c, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem tensorNaturality : Specs.JointFoundations.FND08.FreeObjects.tensorNaturality := by
  intro R _ M N P _ _ _ _ _ _ X Y Z _ _ _ _ _ _ f g k h x y
  exact ⟨TensorProduct.map_tmul f g x y, rfl⟩

def tensorHom (R : Type u) [CommRing R] (B : ModuleCat.{u} R) :
    tensorWith R B ⊣ homFrom R B :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun A C => ModuleCat.homEquiv.trans
      (((TensorProduct.lift.equiv (RingHom.id R) A B C).symm.toEquiv).trans
        (ModuleCat.homEquiv (M := A) (N := (homFrom R B).obj C)).symm)
    homEquiv_naturality_left_symm := by
      intro A A' C f g
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      rfl
    homEquiv_naturality_right := by
      intros
      rfl
  }

theorem tensorAdjunction : Specs.JointFoundations.FND08.FreeObjects.tensorAdjunction := by
  intro R _ B
  refine ⟨tensorHom R B, ?_⟩
  intro A C h x y
  rw [tensorHom, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end JointFoundations.FND08.FreeObjects
