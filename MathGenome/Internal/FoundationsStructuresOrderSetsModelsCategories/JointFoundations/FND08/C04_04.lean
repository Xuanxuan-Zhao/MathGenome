import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C04_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Monoidal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C03_03

open CategoryTheory MonoidalCategory
open Specs.JointFoundations.FND08.FreeObjects
namespace JointFoundations.FND08.ModuleTensor

theorem constraints : Specs.JointFoundations.FND08.ModuleTensor.constraints := by
  intro R _
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, rfl, ?_⟩
  intro A B C D
  exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun r a => TensorProduct.lid_tmul a r, fun r a => TensorProduct.rid_tmul a r,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem coherence : Specs.JointFoundations.FND08.ModuleTensor.coherence := by
  intro R _ A B C D
  exact ⟨pentagon A B C D, triangle A B,
    BraidedCategory.braiding_tensor_right_hom A B C,
    BraidedCategory.braiding_tensor_left_hom A B C, SymmetricCategory.symmetry A B⟩

theorem closedTensor : Specs.JointFoundations.FND08.ModuleTensor.closedTensor := by
  intro R _
  refine ⟨⟨inferInstance⟩, ?_⟩
  intro B
  let i : ihom B ≅ homFrom R B := NatIso.ofComponents
    (fun C => (ModuleCat.homLinearEquiv (R := R) (S := R) (M := B) (N := C)).toModuleIso)
    (by intros; rfl)
  refine ⟨rfl, i, FreeObjects.tensorHom R B, ?_⟩
  intro A C h
  rw [FreeObjects.tensorHom, Adjunction.mkOfHomEquiv_homEquiv]
  refine ⟨?_, fun _ _ => rfl⟩
  unfold Specs.JointFoundations.FND08.RightTensorHomEquiv
    Specs.JointFoundations.FND08.RightTensorAdjunction
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply]
  rfl

end JointFoundations.FND08.ModuleTensor
