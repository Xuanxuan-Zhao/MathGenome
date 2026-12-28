import Mathlib.Logic.Small.Set
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Elimination

open FirstOrder FirstOrder.Language
universe u v w

namespace JointFoundations.FND03

variable {L : Language.{u,v}}

/-- The free variables are indexed by the same finite tuple on both sides,
including the empty tuple for sentences. -/
def EliminatesQuantifiers (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (p : TupleFormula L n),
    ∃ q : TupleFormula L n, q.IsQF ∧ (p ⇔[T] q)

/-- The true literals in the canonical expansion naming each element. -/
def atomicDiagram (M : Type w) [L.Structure M] [Nonempty M] : L[[M]].Theory :=
  {p | p ∈ L.elementaryDiagram M ∧
    (p.IsAtomic ∨ ∃ q : L[[M]].Sentence, q.IsAtomic ∧ p = q.not)}

/-- Every model embedding satisfies the formula clause of an elementary embedding. -/
def ModelComplete (T : L.Theory) : Prop :=
  ∀ (M N : Theory.ModelType.{u,v,max u v w} T) (f : M ↪[L] N)
    (n : ℕ) (p : TupleFormula L n) (x : Fin n → M),
      p.Realize (f ∘ x) ↔ p.Realize x

universe a b

private theorem smallHull {M : Type a} [L.Structure M] [Nonempty M]
    {ι : Type b} [Small.{max u v} ι] (x : ι → M) :
    ∃ S : L.ElementarySubstructure M, Small.{max u v} S ∧ ∀ i, x i ∈ S := by
  let C := Substructure.closure (L.sum L.skolem₁) (Set.range x)
  refine ⟨C.elementarySkolem₁Reduct, ?_, fun i => ?_⟩
  · rw [Substructure.coeSort_elementarySkolem₁Reduct]
    exact Substructure.small_closure
  · exact Substructure.subset_closure (L := L.sum L.skolem₁)
      (Set.mem_range_self (f := x) i)

private theorem realizeSmall {T : L.Theory} (h : ModelComplete.{u,v,w} T)
    (M : Theory.ModelType.{u,v,a} T) (N : Theory.ModelType.{u,v,b} T)
    [Small.{max u v} M] [Small.{max u v} N]
    (f : M ↪[L] N) (n : ℕ) (p : TupleFormula L n) (x : Fin n → M) :
    p.Realize (f ∘ x) ↔ p.Realize x := by
  have : Small.{max u v w} M := small_lift.{_,w,max u v} M
  have : Small.{max u v w} N := small_lift.{_,w,max u v} N
  let A : Theory.ModelType.{u,v,max u v w} T := M.shrink
  let B : Theory.ModelType.{u,v,max u v w} T := N.shrink
  let e : M ≃[L] A := (equivShrink.{max u v w} M).inducedStructureEquiv
  let d : N ≃[L] B := (equivShrink.{max u v w} N).inducedStructureEquiv
  let g := d.toEmbedding.comp (f.comp e.symm.toEmbedding)
  have eq : g ∘ (e ∘ x) = d ∘ (f ∘ x) := by
    funext i
    change d (f (e.symm (e (x i)))) = d (f (x i))
    exact congrArg (fun z => d (f z)) (e.symm_apply_apply (x i))
  have H := h A B g n p (e ∘ x)
  rw [eq, StrongHomClass.realize_formula d, StrongHomClass.realize_formula e] at H
  exact H

/-- Take a Skolem hull of the tuple, then a hull of its entire image.
Both hulls fit in the test universe even for unrelated ambient universes. -/
theorem ModelComplete_realize {T : L.Theory} (h : ModelComplete.{u,v,w} T)
    (M : Theory.ModelType.{u,v,a} T) (N : Theory.ModelType.{u,v,b} T)
    (f : M ↪[L] N) (n : ℕ) (p : TupleFormula L n) (x : Fin n → M) :
    p.Realize (f ∘ x) ↔ p.Realize x := by
  obtain ⟨A, hA, hx⟩ := smallHull (L := L) x
  let y : Fin n → A := fun i => ⟨x i, hx i⟩
  let g : A ↪[L] N := f.domRestrict A.toSubstructure
  obtain ⟨B, hB, hg⟩ := smallHull (L := L) g
  let k : A ↪[L] B := g.codRestrict B.toSubstructure hg
  exact (B.subtype.map_formula p (k ∘ y)).trans
    ((realizeSmall h (Theory.ModelType.of T A) (Theory.ModelType.of T B) k n p y).trans
      (A.subtype.map_formula p y).symm)


/-- S is a model companion of T. The common universe for models can be
arbitrarily large and accommodates the symbols of the language. -/
def ModelCompanion (T S : L.Theory) : Prop :=
  ModelComplete.{u,v,max u v w} S ∧
    (∀ M : Theory.ModelType.{u,v,max u v w} T,
      ∃ N : Theory.ModelType.{u,v,max u v w} S, Nonempty (M ↪[L] N)) ∧
    (∀ N : Theory.ModelType.{u,v,max u v w} S,
      ∃ M : Theory.ModelType.{u,v,max u v w} T, Nonempty (N ↪[L] M))

/-- S extends T and is a model completion of T. -/
def ModelCompletion (T S : L.Theory) : Prop :=
  T ⊆ S ∧ ModelComplete.{u,v,max u v w} S ∧
    (∀ M : Theory.ModelType.{u,v,max u v w} T,
      ∃ N : Theory.ModelType.{u,v,max u v w} S, Nonempty (M ↪[L] N)) ∧
    ∀ M : Theory.ModelType.{u,v,max u v w} T,
      Complete ((lhomWithConstants L M).onTheory S ∪ atomicDiagram (L := L) M)

theorem modelCompanion_of_completion {T S : L.Theory}
    (h : ModelCompletion.{u,v,w} T S) : ModelCompanion.{u,v,w} T S :=
  ⟨h.2.1, h.2.2.1, fun N => ⟨N.subtheoryModel h.1, ⟨Embedding.refl L N⟩⟩⟩

end JointFoundations.FND03
