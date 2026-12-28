import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.PresentableComplete
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CocontinuousAdjoint
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

open CategoryTheory Limits

namespace JointFoundations.FND08
universe w u

theorem presentableDiagonal :
    Specs.JointFoundations.FND08.presentableDiagonal.{w,u} := by
  intro C _ _ J _
  have hs : LocallySmall.{w} (J ⥤ C) := inferInstance
  have hp : PreservesColimitsOfSize.{w,w} (Functor.const J : C ⥤ J ⥤ C) :=
    inferInstance
  exact ⟨hs, hp, (cocontinuousAdjoint (Functor.const J : C ⥤ J ⥤ C)).mpr hp⟩

theorem diagonalCounitLimit :
    Specs.JointFoundations.FND08.diagonalCounitLimit.{w,u} := by
  intro C _ J _ R a D
  refine ⟨{ lift := fun s => a.homEquiv s.pt D s.π
            fac := ?_
            uniq := ?_ }⟩
  · intro s j
    have h := (a.homEquiv s.pt D).symm_apply_apply s.π
    rw [a.homEquiv_counit] at h
    exact NatTrans.congr_app h j
  · intro s m hm
    apply (a.homEquiv s.pt D).symm.injective
    rw [Equiv.symm_apply_apply, a.homEquiv_counit]
    exact NatTrans.ext (funext hm)

theorem presentableComplete :
    Specs.JointFoundations.FND08.presentableComplete.{w,u} := by
  intro C _ _
  constructor
  intro J _
  obtain ⟨R, ⟨a⟩⟩ := (presentableDiagonal C J).2.2.exists_rightAdjoint
  constructor
  intro D
  obtain ⟨h⟩ := diagonalCounitLimit a D
  exact ⟨⟨⟨_, h⟩⟩⟩

end JointFoundations.FND08
