import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.TreeEvaluation

universe s x u
namespace JointFoundations.FND01.Tree
open UniversalAlgebra

variable {S : Signature.{s}} {X : Type x}

private theorem childCount {σ : S.Symbol} (c : Fin (S.arity σ) → Term S X)
    (i : Fin (S.arity σ)) : nodeCount (c i) ≤ ∑ j, nodeCount (c j) :=
  Finset.single_le_sum (f := fun j => nodeCount (c j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem height_lt_nodeCount (t : Term S X) : height t < nodeCount t := by
  induction t with
  | var => exact Nat.zero_lt_succ _
  | app σ c ih =>
    rw [height, nodeCount]
    apply Nat.lt_succ_of_le
    apply Finset.sup_le
    intro i _
    exact Nat.le_trans (ih i) (childCount (σ := σ) c i)

theorem immediate_lt {a t : Term S X} (h : Immediate a t) :
    height a < height t ∧ nodeCount a < nodeCount t := by
  obtain ⟨σ, c, i, rfl, rfl⟩ := h
  simp only [height, nodeCount]
  exact ⟨Finset.le_sup (f := fun j => height (c j) + 1) (Finset.mem_univ i),
    Nat.lt_succ_of_le (childCount (σ := σ) c i)⟩

theorem immediate_wf : WellFounded (Immediate (S := S) (X := X)) :=
  Subrelation.wf (fun h => (immediate_lt h).1) (measure height).wf

theorem finiteTree : TreeSpec.{s,x} := by
  intro S X
  refine ⟨?_, ?_, Term.var_ne_app, ?_, height_lt_nodeCount,
    fun _ _ h => immediate_lt h, immediate_wf⟩
  · intro t
    cases t with
    | var a => exact Or.inl ⟨a, rfl⟩
    | app σ c => exact Or.inr ⟨σ, c, rfl⟩
  · exact fun _ _ h => Term.var.inj h
  · intro σ τ c d
    exact Iff.of_eq (Term.app.injEq σ c τ d)

theorem evaluation : EvaluationSpec.{s,x,u} := by
  intro S X B M v
  refine ⟨⟨Term.eval_var M v, Term.eval_app M v⟩, ?_⟩
  rintro f ⟨hv, ha⟩
  funext t
  induction t with
  | var a => exact hv a
  | app σ c ih =>
    rw [ha, Term.eval_app]
    exact congrArg (M.op σ) (funext ih)

end JointFoundations.FND01.Tree
