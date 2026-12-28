import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Avoid
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TermModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Sound
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C03_02

open FirstOrder FirstOrder.Language
universe u v
namespace JointFoundations.FND03
open TermModel

theorem omitMeagre {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory)
    (hT : T.IsSatisfiable) (Q : ∀ n, Set (TypeSpace T n)) (hQ : ∀ n, IsMeagre (Q n)) :
    ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧
      ∀ n (a : Fin n → M), T.typeOf a ∉ Q n := by
  obtain ⟨S, _, cover, U, ext, hU, hw, avoid⟩ := avoidingExtension T hT Q hQ
  have hc : Hilbert.Consistent U := by
    obtain ⟨N⟩ := hU.1
    intro h
    exact Sentence.not_realize_bot N (provesSound h N)
  have hd : ∀ s, Hilbert.Proves U s → s ∈ U :=
    fun _ h => hU.mem_of_models (Theory.models_sentence_iff.mpr fun N => provesSound h N)
  obtain ⟨_, hn, str, hcorrect⟩ :=
    termModel.{u,v,0} U hc hd hU.2 hw ⟨(L.con 0).term⟩
  obtain ⟨_, _, _, _, _, truth, substTruth⟩ := hcorrect
  let := (L.lhomWithConstants ℕ).reduct (Carrier U)
  have : Carrier U ⊨ T := by
    apply Theory.model_iff_subset_completeTheory.mpr
    intro φ hφ
    exact ((L.lhomWithConstants ℕ).realize_onSentence (Carrier U) φ).mp
      ((truth _).mpr (ext ⟨φ, hφ, rfl⟩))
  have surj : Function.Surjective (cls U) := fun a => Quot.exists_rep a
  -- Closed terms live in the function-symbol universe. Transport the reduct
  -- to the common universe of both sorts of symbols.
  let e : Carrier U ≃ ULift.{v} (Carrier U) := Equiv.ulift.symm
  let : L.Structure (ULift.{v} (Carrier U)) := e.inducedStructure
  let M := Theory.ModelType.equivInduced (M := Theory.ModelType.of T (Carrier U)) e
  let f : M ≃[L] Carrier U := e.inducedStructureEquiv.symm
  refine ⟨M, (e.surjective.comp surj).countable, ?_⟩
  intro n a ha
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (cover n ha)
  choose t ht using fun i => surj (f (a i))
  obtain ⟨η, disj, mem⟩ := avoid n k t
  apply Set.disjoint_left.mp disj _ hk
  rw [typeOf_mem_typeBasic, ← StrongHomClass.realize_formula f, show ⇑f ∘ a = cls U ∘ t from (funext ht).symm]
  exact ((L.lhomWithConstants ℕ).realize_onFormula η).mp
    ((substTruth _ t).mpr mem)

theorem nonisolated_nowhereDense {L : Language.{u,v}} {T : L.Theory} {n : ℕ}
    (p : TypeSpace T n) (hp : ¬ IsIsolatedType p) :
    IsNowhereDense ({p} : Set (TypeSpace T n)) := by
  rw [nowhereDense_iff, isClosed_singleton.closure_eq]
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have e : x = p := Set.mem_singleton_iff.mp (interior_subset hx)
  subst x
  apply hp
  apply (isolated_iff_open p).mpr
  exact isOpen_iff_mem_nhds.mpr fun y hy => by
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact mem_interior_iff_mem_nhds.mp hx

theorem omitNonisolated {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory)
    (hT : T.IsSatisfiable) (Q : ∀ n, Set (TypeSpace T n)) (hc : ∀ n, (Q n).Countable)
    (h : ∀ n, ∀ p ∈ Q n, ¬ IsIsolatedType p) :
    ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧
      ∀ n (a : Fin n → M), T.typeOf a ∉ Q n := by
  apply omitMeagre T hT Q
  intro n
  rw [← Set.biUnion_of_singleton (Q n)]
  exact isMeagre_biUnion (hc n) fun p hp => (nonisolated_nowhereDense p (h n p hp)).isMeagre

end JointFoundations.FND03
