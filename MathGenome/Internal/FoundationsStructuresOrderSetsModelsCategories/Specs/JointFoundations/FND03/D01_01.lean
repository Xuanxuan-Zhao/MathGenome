import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SplitRank

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
open JointFoundations.FND03
universe u v w z
namespace Specs.JointFoundations.FND03

def stableTypeDefinition_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel_value T)
    (hs : Stable_value T) (M : Theory.ModelType.{u,v,w} T) (A : Set M) 
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (p : TypesOver L A m),
    ∃ ψ : L[[A]].Formula (Fin n), ∀ b : Fin n → A,
      ψ.Realize (Subtype.val ∘ b) ↔ Formula.equivSentence (localInstance_value φ b) ∈ p

def stableLocalBound_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel_value T)
    (hs : Stable_value T) (M : Theory.ModelType.{u,v,w} T) (A : Set M) (κ : Cardinal.{max u v w})
    (hk : lift.{w} (tau_value L) ≤ κ) (ha : lift.{max u v} #A ≤ κ) 
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)),
    lift.{max u v} #(localTypes_value φ A) ≤ κ

def stableTypeBound_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel_value T)
    (hs : Stable_value T) (M : Theory.ModelType.{u,v,w} T) (A : Set M) (κ : Cardinal.{max u v w})
    (hk : lift.{w} (tau_value L) ≤ κ) (ha : lift.{max u v} #A ≤ κ) (m : ℕ),
    #(TypesOver L A m) ≤ κ ^ lift.{w} (tau_value L)

def stableOfPower_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel_value T)
    (hs : Stable_value T) (κ : Cardinal.{w})
    (hk : lift.{w} (tau_value L) ≤ lift.{max u v} κ)
    (hp : lift.{max u v} κ ^ lift.{w} (tau_value L) = lift.{max u v} κ),
    StabilityCardinal_value T κ

def stableExternalTrace_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel_value T)
    (hs : Stable_value T) (M : Theory.ModelType.{u,v,w} T) (A : Set M) 
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (c : Fin m → N),
    ∃ ψ : L[[A]].Formula (Fin n), ∀ b : Fin n → A,
      ψ.Realize (Subtype.val ∘ b) ↔ φ.Realize (Sum.elim c (e ∘ Subtype.val ∘ b))

end Specs.JointFoundations.FND03
