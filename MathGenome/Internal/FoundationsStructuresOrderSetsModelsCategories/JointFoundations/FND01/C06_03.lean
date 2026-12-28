import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.MatrixCoordinates
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C06_03

namespace JointFoundations.FND01.C06_03

universe u v w z i j h i' j'

theorem finiteCoordinates : Specs.JointFoundations.FND01.C06_03.finiteCoordinates.{u,v,w,z,i,j,h} :=
  ⟨@MatrixCoordinates.coordinates, @MatrixCoordinates.matrixBijection,
   @MatrixCoordinates.matrixColumn, @MatrixCoordinates.matrixEvaluation,
   @MatrixCoordinates.matrixComposition⟩

theorem relabel : Specs.JointFoundations.FND01.C06_03.relabel.{u,v,j,j'} := by
  intro K _ V _ _ J _ J' _ b b' ρ hb x k
  have he : b' = b.reindex ρ.symm := by
    apply DFunLike.ext
    intro l
    rw [hb, Module.Basis.reindex_apply]
    rfl
  rw [he]
  exact b.repr_reindex_apply x ρ.symm k

theorem changeBases : Specs.JointFoundations.FND01.C06_03.changeBases.{u,v,w,i,j,i',j'} := by
  intro K _ V _ _ W _ _ J _ J' _ I _ I' _ b b' c c' T
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

theorem conjugation : Specs.JointFoundations.FND01.C06_03.conjugation.{u,v,j,j'} := by
  intro K _ V _ _ J _ J' _ b b' T
  exact changeBases b b' b b' T

end JointFoundations.FND01.C06_03
