import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
open JointFoundations.FND03
universe u v w z

namespace Specs.JointFoundations.FND03

def CompleteWithInfiniteModel_type := ∀ {L : Language.{u,v}} (T : L.Theory), Prop

def CompleteWithInfiniteModel_value {L : Language.{u,v}} (T : L.Theory) : Prop :=
  T.IsComplete ∧ ∃ M : Theory.ModelType.{u,v,max u v} T, Infinite M

def tau_type := ∀ (L : Language.{u,v}), Cardinal.{max u v}

noncomputable def tau_value (L : Language.{u,v}) : Cardinal.{max u v} :=
  max L.card ℵ₀

def CategoricalIn_type := ∀ {L : Language.{u,v}} (T : L.Theory) (μ : Cardinal.{w}), Prop

def CategoricalIn_value {L : Language.{u,v}} (T : L.Theory) (μ : Cardinal.{w}) : Prop :=
  (∃ M : Theory.ModelType.{u,v,w} T, #M = μ) ∧ μ.Categorical T

def OrderPattern_type := ∀ {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {M : Type w} [L.Structure M] [Nonempty M] {I : Type z} [LinearOrder I]
    (a : I → Fin m → M) (b : I → Fin n → M), Prop

def OrderPattern_value {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {M : Type w} [L.Structure M] [Nonempty M] {I : Type z} [LinearOrder I]
    (a : I → Fin m → M) (b : I → Fin n → M) : Prop :=
  ∀ i j : I, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

def HasOrderProperty_type := ∀ {L : Language.{u,v}} (T : L.Theory) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)), Prop

def HasOrderProperty_value {L : Language.{u,v}} (T : L.Theory) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) : Prop :=
  ∀ k : ℕ, ∃ (M : Theory.ModelType.{u,v,max u v} T)
    (a : Fin k → Fin m → M) (b : Fin k → Fin n → M), OrderPattern_value φ a b

def localInstance_type := ∀ {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {A : Type w} (b : Fin n → A), L[[A]].Formula (Fin m)

def localInstance_value {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {A : Type w} (b : Fin n → A) : L[[A]].Formula (Fin m) :=
  BoundedFormula.constantsVarsEquiv.symm
    (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ b)))

def localTypes_type := ∀ {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {M : Type w} [L.Structure M] [Nonempty M] (A : Set M), Set (Set (Fin n → A))

def localTypes_value {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) : Set (Set (Fin n → A)) :=
  Set.range fun p : TypesOver L A m =>
    { b : Fin n → A | Formula.equivSentence (localInstance_value φ b) ∈ p }

def StabilityCardinal_type := ∀ {L : Language.{u,v}} (T : L.Theory) (κ : Cardinal.{w}), Prop

def StabilityCardinal_value {L : Language.{u,v}} (T : L.Theory) (κ : Cardinal.{w}) : Prop :=
  Cardinal.lift.{w} (tau_value L) ≤ Cardinal.lift.{max u v} κ ∧
    ∀ (M : Theory.ModelType.{u,v,max u v w} T) (A : Set M),
      #A ≤ Cardinal.lift.{max u v} κ →
      #(TypesOver L A 1) ≤ Cardinal.lift.{max u v} κ

def Stable_type := ∀ {L : Language.{u,v}} (T : L.Theory), Prop

def Stable_value {L : Language.{u,v}} (T : L.Theory) : Prop :=
  ∃ κ : Cardinal.{max u v}, StabilityCardinal_value T κ

def OmegaStable_type := ∀ {L : Language.{u,v}} (T : L.Theory), Prop

def OmegaStable_value {L : Language.{u,v}} (T : L.Theory) : Prop :=
  StabilityCardinal_value T (ℵ₀ : Cardinal.{max u v})

end Specs.JointFoundations.FND03
