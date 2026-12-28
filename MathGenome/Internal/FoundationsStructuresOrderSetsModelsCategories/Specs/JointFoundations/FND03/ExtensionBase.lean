import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DivRank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Nonfork

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w t
namespace Specs.JointFoundations.FND03

def divRank_disjunction_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {n d k h r : ℕ} {m : Fin d → ℕ}
    {Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))}
    {P : Set (Fin n → M)} (Q : Fin r → Set (Fin n → M)),
    (∀ a ∈ P, ∃ i, a ∈ Q i) → divRankGE Δ k P h →
    ∃ i, divRankGE Δ k (P ∩ Q i) h

def extensionBase_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → SimpleTheory_value T →
    ∀ {A : Set M} {α : Type t} (p : (namedTheory L A).CompleteType α),
      ¬ TypeForksOver_value L κ A p

def global_nonforking_extension_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → SimpleTheory_value T →
    ∀ {A : Set M} {α : Type t} (p : (namedTheory L A).CompleteType α),
      ∃ q : GlobalType_value L M α, restrictParameters (Set.subset_univ A) q = p ∧
        ¬ TypeForksOver_value L κ A q

end Specs.JointFoundations.FND03
