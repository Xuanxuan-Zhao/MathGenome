import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork
import Mathlib.SetTheory.Cardinal.Continuum

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w
namespace JointFoundations.FND03.DivTree

/-- The newest edge is at the head. -/
def node {J : Type*} (f : ℕ → J) : ℕ → List J
  | 0 => []
  | n+1 => f n :: node f n

structure Chain (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] (m : ℕ) where
  F : ℕ → Set M
  finite : ∀ n, (F n).Finite
  mono : Monotone F
  d : ℕ → ℕ
  φ : ∀ n, L.Formula (Fin m ⊕ Fin (d n))
  b : ∀ n, Fin (d n) → M
  mem : ∀ n i, b n i ∈ F (n+1)
  consistent : ∀ D : Finset ℕ, ∃ a : Fin m → M, ∀ n ∈ D, (φ n).Realize (Sum.elim a (b n))
  k : ℕ → ℕ
  pos : ∀ n, 0 < k n
  witness : ∀ n, ∃ (I : Type w) (_ : LinearOrder I) (_ : Infinite I)
    (s : I → Fin (d n) → M) (i : I), (∀ j, i ≤ j) ∧ s i = b n ∧
    Specs.JointFoundations.FND03.IsIndiscernibleOver_value L (F n) s ∧
    ∀ j : Fin (k n) → I, Function.Injective j →
      ¬ ∃ a : Fin m → M, ∀ r, (φ n).Realize (Sum.elim a (s (j r)))

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {m : ℕ}
  {N J : Type (max u v w)} [L.Structure N] [Nonempty N]

structure Tree (C : Chain L M m) (J : Type (max u v w)) (A : Set N) where
  copy : List J → M ↪ₑ[L] N
  coherent : ∀ l j x, x ∈ C.F l.length → copy (j :: l) x = copy l x
  covers : ∀ l x, x ∈ C.F l.length → copy l x ∈ A
  sibling : ∀ l : List J, ∀ j : Fin (C.k l.length) → J, Function.Injective j →
    ¬ ∃ a : Fin m → N, ∀ r, (C.φ l.length).Realize
      (Sum.elim a (copy (j r :: l) ∘ C.b l.length))

@[simp] theorem node_length {J : Type*} (f : ℕ → J) (n : ℕ) : (node f n).length = n := by
  induction n <;> simp [node, *]

def Tree.edge {C : Chain L M m} {A : Set N} (t : Tree C J A)
    (f : ℕ → J) (n : ℕ) (i : Fin (C.d n)) : A :=
  ⟨t.copy (node f (n+1)) (C.b n i), t.covers _ _ (by rw [node_length]; exact C.mem n i)⟩

def Tree.Fits {C : Chain L M m} {A : Set N} (t : Tree C J A)
    (p : TypesOver L A m) (f : ℕ → J) : Prop :=
  ∀ n, Specs.JointFoundations.FND03.instanceSentence_value (C.φ n) (t.edge f n) ∈ p

end JointFoundations.FND03.DivTree

namespace Specs.JointFoundations.FND03
open JointFoundations.FND03.DivTree

def dividingTree_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {m : ℕ}
    (C : Chain L M m) (J : Type (max u v w)) [LinearOrder J], 𝔠 ≤ #J → #J < #J ^ ℵ₀ →
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (A : Set N) (t : Tree C J A), #A ≤ #J ∧
      (∀ f, ∃ p, t.Fits p f) ∧
      (∀ p, #{f | t.Fits p f} ≤ 𝔠) ∧ #J < #(TypesOver L A m) ∧
      ∀ (d : ℕ) (ψ : L.Formula (Fin m ⊕ Fin d)),
        (∀ n, (⟨C.d n,C.φ n⟩ : Σ r, L.Formula (Fin m ⊕ Fin r)) = ⟨d,ψ⟩) →
        #J < #(localTypes_value ψ A)

def largeBranching_type : Prop :=
  ∀ μ : Cardinal.{w}, ∃ κ : Cardinal.{w}, μ < κ ∧ 𝔠 ≤ κ ∧ κ < κ ^ ℵ₀

end Specs.JointFoundations.FND03
