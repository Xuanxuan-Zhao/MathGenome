import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C01_03

universe u v

namespace Specs.JointFoundations.FND07

def le_cutSup_iffType : Prop :=
  ∀ {P : Type u} {K : Type v} [PartialOrder P] [CompleteLattice K]
    (e : P ↪o K) (C : (cutClosure P).Closeds) (p : P),
    e p ≤ sSup (e '' C.val) ↔ p ∈ C.val

def exists_cutExtensionType : Prop :=
  ∀ {P : Type u} {K : Type v} [PartialOrder P] [CompleteLattice K] (e : P ↪o K),
    ∃ F : (cutClosure P).Closeds ↪o K,
      (∀ C, F C = sSup (e '' C.val)) ∧
      (∀ p, F ((cutClosure P).toCloseds (principalLower p)) = e p) ∧
      ((∀ x : K, sSup (e '' {p | e p ≤ x}) = x) →
       (∀ x : K, sInf (e '' {q | x ≤ e q}) = x) →
       Function.Surjective F ∧
       ∀ x : K, ∃ C : (cutClosure P).Closeds, C.val = {p | e p ≤ x} ∧ F C = x)

end Specs.JointFoundations.FND07
