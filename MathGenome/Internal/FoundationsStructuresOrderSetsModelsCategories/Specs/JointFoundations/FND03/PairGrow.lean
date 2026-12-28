import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PrimeOver
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Pair

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set JointFoundations.FND03
universe u v w z
namespace Specs.JointFoundations.FND03

/-- Total transcendence of the theory is used only for models in the
universe of M. The extension is presented inside an ambient model N. -/
def pairGrow_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] [Uncountable M],
    L.card ≤ ℵ₀ →
    (∀ (N : Type w) [L.Structure N] [Nonempty N], (M ↪ₑ[L] N) →
      IsTotallyTranscendental_value L N) →
    ∃ (q : TypesOver L (univ : Set M) 1),
      (∀ x : Fin 1 → M, tupleTypeOver_value L univ x ≠ q) ∧
      (∀ Δ : Set (L[[(univ : Set M)]].Formula (Fin 1)), Δ.Countable →
        (∀ φ ∈ Δ, Formula.equivSentence φ ∈ q) →
        ∃ x : Fin 1 → M, ∀ φ ∈ Δ, φ.Realize x) ∧
      ∃ (N : Type w) (_ : L.Structure N) (_ : Nonempty N) (e : M ↪ₑ[L] N) (a : N),
        (letI := constantsOn.structure (fun b : (univ : Set M) => e b.val)
         ∀ φ : L[[(univ : Set M)]].Formula (Fin 1),
           Formula.equivSentence φ ∈ q ↔ φ.Realize (fun _ => a)) ∧
        let A := insert a (range e)
        ∃ (S : L.ElementarySubstructure N) (hA : A ⊆ (S : Set N)) (j : M ↪ₑ[L] S),
          (∀ x, (j x).val = e x) ∧ ¬ Function.Surjective j ∧ #S = #M ∧
          (∀ (P : Type z) [L.Structure P] [Nonempty P] (f : A → P),
            IsPartialElementary_value L A f →
            ∃ i : S ↪ₑ[L] P, ∀ x : A, i (inclusion hA x) = f x) ∧
          (∀ n (b : Fin n → S), IsIsolatedType_value (tupleTypeOver_value L A (Subtype.val ∘ b))) ∧
          ∀ (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
            (formulaFiber δ b).Countable →
            (fun x : Fin n → M => j ∘ x) '' formulaFiber δ b = formulaFiber δ (j ∘ b)

end Specs.JointFoundations.FND03
