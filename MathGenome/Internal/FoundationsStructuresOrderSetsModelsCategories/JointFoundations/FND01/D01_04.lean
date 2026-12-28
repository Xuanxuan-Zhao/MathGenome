import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.TreeEvaluation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ConstructorInitial

namespace JointFoundations.FND01.Terms
open UniversalAlgebra Constructor
universe s x u v w

theorem laws : lawsSpec.{s,x,u,v,w} := by
  intro S X B
  constructor
  · funext t
    cases t <;> rfl
  · intro C D p q
    funext t
    cases t <;> rfl

def action (S : Signature.{s}) (X : Type x) : Action.{u,max s x u} where
  obj := H S X
  map := mapH
  map_id B := (laws.{s,x,u,u,u} S X B).1
  map_comp {B C D} := (laws S X B).2 C D

theorem structureData : structureSpec.{s,x,u} := by
  intro S X B b
  refine ⟨(fun t => b (.inl t), ⟨fun σ c => b (.inr ⟨σ, c⟩)⟩), ?_, ?_⟩
  · funext t
    cases t <;> rfl
  · rintro ⟨a, ⟨op⟩⟩ h
    apply Prod.ext
    · exact funext fun t => congrFun h (.inl t)
    · have eq : op = fun σ c => b (.inr ⟨σ, c⟩) :=
        funext fun σ => funext fun c => congrFun h (.inr ⟨σ, c⟩)
      rw [eq]

theorem extension : extensionSpec.{s,x,u} := by
  intro S X B a M
  constructor
  · intro f
    constructor
    · intro h
      exact ⟨fun t => congrFun h (.inl t), fun σ c => congrFun h (.inr ⟨σ, c⟩)⟩
    · rintro ⟨hv, ho⟩
      unfold Intertwines
      funext t
      rcases t with t | ⟨σ, c⟩
      · exact hv t
      · exact ho σ c
  · obtain ⟨h, hu⟩ := Tree.evaluation S X B M a
    exact ⟨Term.eval M a, h, hu⟩

theorem initial : initialSpec.{s,x,u} := by
  intro S X B b
  obtain ⟨⟨a, M⟩, rfl, _⟩ := structureData S X B b
  obtain ⟨he, f, hf, hu⟩ := extension S X B a M
  exact ⟨f, (he f).mpr hf, fun g hg => hu g ((he g).mp hg)⟩

theorem isInitial (S : Signature.{s}) (X : Type x) :
    (action S X).IsInitial (U := Term S X) constructors :=
  initial S X

theorem compareInitial : comparisonSpec.{s,x,u} := by
  intro S X U V a b ha hb
  exact initialEquiv (action S X) (U := U) (V := V) a b ha hb

theorem naturality : naturalitySpec.{s,x,u,v} := by
  intro S X B C M N a p hp
  apply (Tree.evaluation S X C N (p ∘ a)).2
  exact ⟨fun _ => rfl, fun σ c => hp σ (fun i => Term.eval M a (c i))⟩

theorem leaves : leavesSpec.{s,x} := by
  intro S X
  have iffLeaf : Nonempty (Term S X) ↔ Nonempty X ∨ ∃ σ, S.arity σ = 0 := by
    constructor
    · rintro ⟨t⟩
      induction t with
      | var a => exact .inl ⟨a⟩
      | app σ c ih =>
        by_cases h : S.arity σ = 0
        · exact .inr ⟨σ, h⟩
        · exact ih ⟨0, Nat.pos_of_ne_zero h⟩
    · rintro (⟨⟨a⟩⟩ | ⟨σ, h⟩)
      · exact ⟨.var a⟩
      · exact ⟨.app σ (fun i => Fin.elim0 (Fin.cast h i))⟩
  refine ⟨iffLeaf, ?_⟩
  constructor
  · intro h
    exact ⟨⟨fun a => h.false (.var a)⟩, fun σ e =>
      (iffLeaf.mpr (.inr ⟨σ, e⟩)).elim h.false⟩
  · rintro ⟨hx, hs⟩
    constructor
    intro t
    rcases iffLeaf.mp ⟨t⟩ with ⟨⟨a⟩⟩ | ⟨σ, h⟩
    · exact hx.false a
    · exact hs σ h

end JointFoundations.FND01.Terms
