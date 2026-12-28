import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TT
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Degree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeOver

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w z
namespace JointFoundations.FND03

/-- FND03-C05-03. In a countable language the size bound uses |T| = ℵ₀. -/
theorem c05_03 :
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel T →
    L.card ≤ ℵ₀ →
    ((∀ P : Theory.ModelType.{u,v,max u v} T, IsTotallyTranscendental L P) ↔
      OmegaStable T) ∧
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
      ((∀ P : Theory.ModelType.{u,v,max u v} T, IsTotallyTranscendental L P) →
        IsTotallyTranscendental L M) ∧
      (IsTotallyTranscendental L M ↔
        ∀ (n : ℕ) (X : Set (Fin n → M)), (univ : Set M).Definable L X →
          X.Nonempty → ∃ α, HasMorleyRank L X α) ∧
      (IsTotallyTranscendental L M →
        (∀ (n : ℕ) (X : Set (Fin n → M)), (univ : Set M).Definable L X →
          X.Nonempty → ∃ α d, HasMorleyRank L X α ∧ 0 < d ∧ HasMorleyDegree L X α d) ∧
        ∀ A : Set M, ∃ (S : L.ElementarySubstructure M) (hA : A ⊆ (S : Set M)),
          #S ≤ #A + ℵ₀ ∧
          (∀ (N : Type z) [L.Structure N] [Nonempty N] (f : A → N),
            IsPartialElementary L A f →
            ∃ e : S ↪ₑ[L] N, ∀ x : A, e (inclusion hA x) = f x) ∧
          (∀ n (b : Fin n → S), IsIsolatedType (tupleTypeOver L A (Subtype.val ∘ b)))) := by
  intro L T hT hL
  have stable := ttIffOmegaStable hT hL
  refine ⟨stable, ?_⟩
  intro M str ne model
  have ranks := totallyTranscendental_iff_rank L M
  refine ⟨fun h => (stable.mp h).totallyTranscendental hT M, ranks, ?_⟩
  intro ht
  refine ⟨?_, existsPrimeAtomic hL ht⟩
  intro n X dx hx
  obtain ⟨α, hr⟩ := ranks.mp ht n X dx hx
  obtain ⟨B, alg, q, _, _, _, pos, deg⟩ := morleyDegreeQuotient dx hr
  exact ⟨α, _, hr, pos, deg⟩

end JointFoundations.FND03
