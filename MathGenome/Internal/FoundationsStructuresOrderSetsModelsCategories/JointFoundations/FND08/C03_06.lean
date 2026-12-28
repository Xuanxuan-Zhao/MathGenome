import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_06

open CategoryTheory
namespace JointFoundations.FND08
universe u v w z

theorem monad_component_laws : Specs.JointFoundations.FND08.monad_component_laws.{u,v} := by
  intro A _ T X
  exact ⟨T.right_unit X, T.left_unit X, T.assoc X⟩

theorem induced_monad_comonad : Specs.JointFoundations.FND08.induced_monad_comonad.{u,v,w,z} := by
  intro A _ B _ F U a
  exact ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩

def comonadOppositeEquiv (B : Type w) [Category.{z} B] :
    Comonad B ≃ CategoryTheory.Monad Bᵒᵖ where
  toFun G :=
    { toFunctor := G.toFunctor.op
      η := NatTrans.op G.ε
      μ := NatTrans.op G.δ
      assoc X := congrArg Quiver.Hom.op (G.coassoc X.unop)
      left_unit X := congrArg Quiver.Hom.op (G.left_counit X.unop)
      right_unit X := congrArg Quiver.Hom.op (G.right_counit X.unop) }
  invFun T :=
    { toFunctor := T.toFunctor.unop
      ε := NatTrans.unop T.η
      δ := NatTrans.unop T.μ
      coassoc X := congrArg Quiver.Hom.unop (T.assoc (Opposite.op X))
      left_counit X := congrArg Quiver.Hom.unop (T.left_unit (Opposite.op X))
      right_counit X := congrArg Quiver.Hom.unop (T.right_unit (Opposite.op X)) }
  left_inv _ := rfl
  right_inv _ := rfl

theorem comonad_opposite_monad : Specs.JointFoundations.FND08.comonad_opposite_monad.{u,v,w,z} := by
  intro B _
  exact ⟨comonadOppositeEquiv B, fun _ => ⟨rfl, HEq.rfl, HEq.rfl⟩, fun _ => rfl⟩

end JointFoundations.FND08
