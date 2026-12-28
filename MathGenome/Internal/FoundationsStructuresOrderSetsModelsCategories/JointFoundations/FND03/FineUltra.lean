import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C06_01
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.ElementaryMaps

open FirstOrder FirstOrder.Language Filter
universe i u v w
namespace JointFoundations.FND03

theorem extendProperFilter {I : Type i} (F : Filter I) [F.NeBot] :
    ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ ∀ A : Set I, A ∈ F → A ∈ U := by
  obtain ⟨U, h⟩ := Ultrafilter.exists_le F
  exact ⟨U, h, fun _ ha => h ha⟩

theorem diagonalElementary {I : Type i} [Nonempty I] (U : Ultrafilter I)
    (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] :
    ∃ e : M ↪ₑ[L] (U : Filter I).Product (fun _ => M),
      ∀ x : M, e x = (fun _ : I => x : (U : Filter I).Product (fun _ => M)) := by
  refine ⟨⟨fun x => (fun _ : I => x : (U : Filter I).Product (fun _ => M)), ?_⟩,
    fun _ => rfl⟩
  intro n φ x
  exact (ultraproductTruth U (M := fun _ => M) φ (fun j _ => x j)).trans
    (eventually_const (f := (U : Filter I)))

theorem fineUltraproduct {L : Language.{u,v}} (T : L.Theory) (M : Finset T → Type w)
    [∀ s, L.Structure (M s)] [∀ s, Nonempty (M s)]
    (h : ∀ s : Finset T, ∀ φ ∈ s, M s ⊨ (φ : L.Sentence))
    (U : Ultrafilter (Finset T)) (hu : (U : Filter (Finset T)) ≤ atTop) :
    Nonempty ((U : Filter (Finset T)).Product M) ∧
    (U : Filter (Finset T)).Product M ⊨ T := by
  refine ⟨inferInstance, ⟨fun φ hφ => ?_⟩⟩
  rw [Ultraproduct.sentence_realize]
  exact Eventually.filter_mono hu (eventually_atTop.2
    ⟨{⟨φ, hφ⟩}, fun s hs => h s ⟨φ, hφ⟩ (hs (Finset.mem_singleton_self _))⟩)

theorem compactnessUltraproduct {L : Language.{u,v}} (T : L.Theory)
    (h : T.IsFinitelySatisfiable) :
    ∃ (M : ∀ s : Finset T, Theory.ModelType.{u,v,max u v}
          ((s.map (Function.Embedding.subtype fun x => x ∈ T) : Finset L.Sentence) : L.Theory))
      (U : Ultrafilter (Finset T)), (U : Filter (Finset T)) ≤ atTop ∧
      ((U : Filter (Finset T)).Product (fun s => (M s).Carrier) ⊨ T) ∧ T.IsSatisfiable := by
  let M := fun s : Finset T =>
    (h (s.map (Function.Embedding.subtype fun x => x ∈ T)) s.map_subtype_subset).some
  obtain ⟨U, hu, _⟩ := extendProperFilter (atTop : Filter (Finset T))
  have hm : ∀ s : Finset T, ∀ φ ∈ s, (M s).Carrier ⊨ (φ : L.Sentence) := by
    intro s φ hφ
    apply Theory.realize_sentence_of_mem
      ((s.map (Function.Embedding.subtype fun x => x ∈ T) : Finset L.Sentence) : L.Theory)
    exact Finset.mem_map.mpr ⟨φ, hφ, rfl⟩
  obtain ⟨hn, ht⟩ := fineUltraproduct T (fun s => (M s).Carrier) hm U hu
  exact ⟨M, U, hu, ht, ⟨Theory.ModelType.of T
    ((U : Filter (Finset T)).Product (fun s => (M s).Carrier))⟩⟩

end JointFoundations.FND03
