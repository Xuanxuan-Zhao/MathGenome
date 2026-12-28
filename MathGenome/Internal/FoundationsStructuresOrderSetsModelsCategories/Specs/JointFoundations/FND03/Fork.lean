import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Indisc
import Mathlib.SetTheory.Ordinal.Basic

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w t

namespace Specs.JointFoundations.FND03

def GlobalType_type := ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] (α : Type t), Type (max u v w t)

def GlobalType_value (L : Language.{u,v}) (M : Type w) [L.Structure M] (α : Type t) : Type (max u v w t) :=
  (namedTheory L (Set.univ : Set M)).CompleteType α

/- Choose the degree κ large enough for countable witnesses and the sets at hand. -/
def IsAmbient_type := ∀ {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}), Prop

def IsAmbient_value {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) : Prop :=
  CompleteWithInfiniteModel_value T ∧ (M ⊨ T) ∧ ℵ₀ < κ ∧ IsSaturated_value L M κ ∧
  ∀ A : Set M, #A < κ → ∀ f : A → M, IsPartialElementary_value L A f →
    ∃ e : M ≃[L] M, ∀ a : A, e a.val = f a

def instanceSentence_type := ∀ {L : Language.{u,v}} {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) {B : Type w} (b : Fin n → B), L[[B]][[α]].Sentence

def instanceSentence_value {L : Language.{u,v}} {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) {B : Type w} (b : Fin n → B) : L[[B]][[α]].Sentence :=
  Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm
    (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ b))))

/- Use the uniform finite inconsistency formulation of L10129–31. A finite conjunction
with parameters in M has a realization in an elementary extension iff it has one in M.
The index order can be transported to the universe of M since its size is below κ. -/
def DividesOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M), Prop

def DividesOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M) : Prop :=
  ∃ (I : Type w) (_ : LinearOrder I) (_ : Infinite I), #I < κ ∧
    ∃ (s : I → Fin n → M) (i₀ : I), (∀ i, i₀ ≤ i) ∧ s i₀ = b ∧
      IsIndiscernibleOver_value L A s ∧
      ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → I, Function.Injective j →
        ¬ ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (j r)))

def ForksOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M), Prop

def ForksOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M) : Prop :=
  ∃ (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M),
    (∀ i, DividesOver_value L κ A (ψ i) (c i)) ∧
    ∀ a : α → M, φ.Realize (Sum.elim a b) → ∃ i, (ψ i).Realize (Sum.elim a (c i))

def TypeDividesOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α), Prop

def TypeDividesOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → B),
    instanceSentence_value φ b ∈ p ∧ DividesOver_value L κ A φ (fun i => (b i).val)

def TypeForksOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α), Prop

def TypeForksOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → B),
    instanceSentence_value φ b ∈ p ∧ ForksOver_value L κ A φ (fun i => (b i).val)

def IndependentOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} (a : α → M) (B : Set M), Prop

def IndependentOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} (a : α → M) (B : Set M) : Prop :=
  ∀ (n : ℕ) (j : Fin n → α),
    ¬ TypeForksOver_value L κ A ((namedTheory L (A ∪ B)).typeOf (a ∘ j))

def SetsIndependentOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) (X B : Set M), Prop

def SetsIndependentOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) (X B : Set M) : Prop :=
  IndependentOver_value L κ A (fun x : X => x.val) B

def IsMorleySequence_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} (s : ℕ → α → M), Prop

def IsMorleySequence_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} (s : ℕ → α → M) : Prop :=
  IsIndiscernibleOver_value L A s ∧
  ∀ i, ¬ TypeDividesOver_value L κ A
    ((namedTheory L (A ∪ ⋃ j < i, Set.range (s j))).typeOf (s i))

def IsStationary_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w}) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α), Prop

def IsStationary_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w}) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α) : Prop :=
  ∃! q : GlobalType_value L M α,
    restrictParameters (Set.subset_univ B) q = p ∧ ¬ TypeForksOver_value L κ B q

def SimpleTheory_type := ∀ {L : Language.{u,v}} (T : L.Theory), Prop

def SimpleTheory_value {L : Language.{u,v}} (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] (κ : Cardinal.{max u v}),
    IsAmbient_value T M κ → ∀ B : Set M, #B < κ →
    ∀ (n : ℕ) (p : TypesOver L B n), ∃ A : Set M, A ⊆ B ∧ #A ≤ tau_value L ∧
      ¬ TypeDividesOver_value L κ A p

def Superstable_type := ∀ {L : Language.{u,v}} (T : L.Theory), Prop

def Superstable_value {L : Language.{u,v}} (T : L.Theory) : Prop :=
  Stable_value T ∧
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] (κ : Cardinal.{max u v}),
    IsAmbient_value T M κ → ∀ B : Set M, #B < κ →
    ∀ (n : ℕ) (p : TypesOver L B n), ∃ A : Set M, A ⊆ B ∧ A.Finite ∧
      ¬ TypeForksOver_value L κ A p

/- Foundation rank on types over small sets in the chosen ambient model. At zero the
condition is vacuous. At a successor the largest predecessor suffices, and at a limit
the condition collects all earlier bounds. Use in simple theories, or as U in stable ones. -/
def SURankGE_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) (δ : Ordinal.{w}), Prop

def SURankGE_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) (δ : Ordinal.{w}) : Prop :=
  ∀ β : Ordinal.{w}, β < δ →
    ∃ (C : Set M) (h : B ⊆ C) (q : TypesOver L C n),
      #C < κ ∧ restrictParameters h q = p ∧ TypeForksOver_value L κ B q ∧
      SURankGE_value L κ q β
termination_by δ

def URankGE_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) (δ : Ordinal.{w}), Prop

def URankGE_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) (δ : Ordinal.{w}) : Prop :=
  SURankGE_value L κ p δ

def HasInfiniteSURank_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n), Prop

def HasInfiniteSURank_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) : Prop :=
  ∀ δ : Ordinal.{w}, SURankGE_value L κ p δ

def HasInfiniteURank_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n), Prop

def HasInfiniteURank_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) : Prop :=
  ∀ δ : Ordinal.{w}, URankGE_value L κ p δ

def inconsistent_iff_uniform_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {α : Type t} {n : ℕ} {I : Type w} [LinearOrder I] [Infinite I]
    {A : Set M} {s : I → Fin n → M} (φ : L.Formula (α ⊕ Fin n))
    (_hs : IsIndiscernibleOver_value L A s),
    (¬ ((L[[(Set.univ : Set M)]].lhomWithConstants α).onTheory
        (namedTheory L (Set.univ : Set M)) ∪
        Set.range (fun i => instanceSentence_value φ
          (fun r => (⟨s i r, Set.mem_univ _⟩ : (Set.univ : Set M))))).IsSatisfiable) ↔
      ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → I, Function.Injective j →
        ¬ ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (j r)))

end Specs.JointFoundations.FND03
