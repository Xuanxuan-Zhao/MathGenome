import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FreeAlgebras

open CategoryTheory
namespace JointFoundations.FND08
universe u v w z

theorem algebra_category_laws : Specs.JointFoundations.FND08.algebra_category_laws.{u,v} := by
  intro A _ T
  exact ⟨fun X => ⟨X.unit, X.assoc, rfl⟩, fun _ _ h => ⟨h.h.symm, rfl⟩,
    fun _ => rfl, fun _ _ _ _ _ => rfl⟩

private theorem monad_eq_of_data {A : Type u} [Category.{v} A]
    (S T : CategoryTheory.Monad A) (hf : S.toFunctor = T.toFunctor)
    (hu : HEq S.η T.η) (hm : HEq S.μ T.μ) : S = T := by
  cases S
  cases T
  cases hf
  cases eq_of_heq hu
  cases eq_of_heq hm
  rfl

theorem free_algebra_adjunction : Specs.JointFoundations.FND08.free_algebra_adjunction.{u,v} := by
  intro A _ T
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro X Y h
    rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  · intro X Y f
    rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  · intro Y
    change T.map (𝟙 Y.A) ≫ Y.a = Y.a
    simp
  · refine monad_eq_of_data T.adj.toMonad T rfl ?_ ?_
    · apply heq_of_eq
      apply NatTrans.ext
      funext X
      change T.η.app X ≫ 𝟙 (T.obj X) = T.η.app X
      simp
    · apply heq_of_eq
      apply NatTrans.ext
      funext X
      change T.map (𝟙 (T.obj X)) ≫ T.μ.app X = T.μ.app X
      simp

theorem algebra_comparison : Specs.JointFoundations.FND08.algebra_comparison.{u,v,w,z} := by
  intro A _ B _ F U a
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, Monad.left_comparison a⟩

end JointFoundations.FND08
