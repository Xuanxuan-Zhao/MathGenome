import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.MacNeille

universe u v
namespace Specs.JointFoundations.FND07

def macNeille_completionType : Prop :=
  ∀ (P : Type u) [PartialOrder P],
    (∀ S : Set (MacNeille P), (sInf S).val = ⋂₀ (Subtype.val '' S) ∧
      (sSup S).val = cutClosure P (⋃₀ (Subtype.val '' S))) ∧
    (∀ p : P, (principalCut P p).val = principalLower p) ∧
    (∀ (A : Set P) (s : P),
      (IsJoin A s → IsJoin (principalCut P '' A) (principalCut P s)) ∧
      (IsMeet A s → IsMeet (principalCut P '' A) (principalCut P s))) ∧
    (∀ C : MacNeille P,
      sSup (principalCut P '' {p | principalCut P p ≤ C}) = C ∧
      sInf (principalCut P '' {p | C ≤ principalCut P p}) = C)

def macNeille_extensionType : Prop :=
  ∀ {P : Type u} {K : Type v} [PartialOrder P] [CompleteLattice K] (e : P ↪o K),
    ∃ F : MacNeille P ↪o K,
      (∀ C, F C = sSup (e '' C.val)) ∧ (∀ p, F (principalCut P p) = e p)

def macNeille_uniqueType : Prop :=
  ∀ {P : Type u} {K : Type v} [PartialOrder P] [CompleteLattice K] (e : P ↪o K),
    (∀ x : K, sSup (e '' {p | e p ≤ x}) = x) →
    (∀ x : K, sInf (e '' {p | x ≤ e p}) = x) →
    ∃! F : MacNeille P ≃o K, ∀ p, F (principalCut P p) = e p

end Specs.JointFoundations.FND07
