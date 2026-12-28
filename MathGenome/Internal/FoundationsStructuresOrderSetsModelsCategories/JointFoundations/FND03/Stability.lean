import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z

namespace JointFoundations.FND03

def CompleteWithInfiniteModel {L : Language.{u,v}} (T : L.Theory) : Prop :=
  T.IsComplete ∧ ∃ M : Theory.ModelType.{u,v,max u v} T, Infinite M

noncomputable def tau (L : Language.{u,v}) : Cardinal.{max u v} :=
  max L.card ℵ₀

def CategoricalIn {L : Language.{u,v}} (T : L.Theory) (μ : Cardinal.{w}) : Prop :=
  (∃ M : Theory.ModelType.{u,v,w} T, #M = μ) ∧ μ.Categorical T

def OrderPattern {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {M : Type w} [L.Structure M] [Nonempty M] {I : Type z} [LinearOrder I]
    (a : I → Fin m → M) (b : I → Fin n → M) : Prop :=
  ∀ i j : I, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

def HasOrderProperty {L : Language.{u,v}} (T : L.Theory) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) : Prop :=
  ∀ k : ℕ, ∃ (M : Theory.ModelType.{u,v,max u v} T)
    (a : Fin k → Fin m → M) (b : Fin k → Fin n → M), OrderPattern φ a b

def localInstance {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {A : Type w} (b : Fin n → A) : L[[A]].Formula (Fin m) :=
  BoundedFormula.constantsVarsEquiv.symm
    (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ b)))

def localTypes {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) : Set (Set (Fin n → A)) :=
  Set.range fun p : TypesOver L A m =>
    { b : Fin n → A | Formula.equivSentence (localInstance φ b) ∈ p }

def StabilityCardinal {L : Language.{u,v}} (T : L.Theory) (κ : Cardinal.{w}) : Prop :=
  Cardinal.lift.{w} (tau L) ≤ Cardinal.lift.{max u v} κ ∧
    ∀ (M : Theory.ModelType.{u,v,max u v w} T) (A : Set M),
      #A ≤ Cardinal.lift.{max u v} κ →
      #(TypesOver L A 1) ≤ Cardinal.lift.{max u v} κ

def Stable {L : Language.{u,v}} (T : L.Theory) : Prop :=
  ∃ κ : Cardinal.{max u v}, StabilityCardinal T κ

def OmegaStable {L : Language.{u,v}} (T : L.Theory) : Prop :=
  StabilityCardinal T (ℵ₀ : Cardinal.{max u v})

end JointFoundations.FND03
