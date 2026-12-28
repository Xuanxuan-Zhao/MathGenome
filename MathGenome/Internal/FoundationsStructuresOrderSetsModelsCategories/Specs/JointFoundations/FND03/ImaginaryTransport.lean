import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImaginaryCodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SortedTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Ambient

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03.Sorted
universe u v w z i k
namespace JointFoundations.FND03.Imaginary

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]

def width : Kind L → ℕ
  | .real => 1
  | .classes p => p.params

def pack : (s : Kind L) → (Fin (width s) → M) → domain M s
  | .real, a => a (0 : Fin 1)
  | .classes p, a => project p a

abbrev Slots {V : Type i} (τ : V → Kind L) := Σ j, Fin (width (τ j))

def assemble [Nonempty M] {V : Type i} (τ : V → Kind L) (x : Slots τ → M) :
    Assignment (expansion L M) τ := fun j => pack _ (fun l => x ⟨j,l⟩)

end JointFoundations.FND03.Imaginary
open JointFoundations.FND03.Imaginary
namespace Specs.JointFoundations.FND03.Imaginary

def representatives_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    [Nonempty M] {V : Type i} (τ : V → Kind L), Function.Surjective (assemble (M := M) τ)

def pullback_type : Prop := ∀ {L : Language.{u,v}} {V : Type i} {τ : V → Kind L}
    (p : JointFoundations.FND03.Sorted.Formula (signature L) τ), ∃ q : L.Formula (Slots τ),
    ∀ {M : Type w} [L.Structure M] [Nonempty M] (x : Slots τ → M),
      q.Realize x ↔ Holds (expansion L M) p (assemble τ x)

def induced_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N),
    ∃ f : JointFoundations.FND03.Sorted.Map (expansion L M) (expansion L N), Elementary f ∧
      ∀ s (x : Fin (width s) → M), f s (pack s x) = pack s (e ∘ x)

def saturated_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    [Nonempty M] {κ : Cardinal.{k}}, IsSaturated_value L M κ → Saturated (expansion L M) κ

def homogeneous_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    [Nonempty M] {κ : Cardinal.{k}}, IsSaturated_value L M κ → IsStronglyHomogeneous_value L M κ →
    ∀ {V : Type i} {τ : V → Kind L}, HasCardinalLT V κ →
    ∀ (a b : Assignment (expansion L M) τ), Agree a b →
    ∃ (e : M ≃[L] M) (f : JointFoundations.FND03.Sorted.Map (expansion L M) (expansion L M)),
      Elementary f ∧ (∀ s, Function.Bijective (f s)) ∧
      (∀ s (x : Fin (width s) → M), f s (pack s x) = pack s (e ∘ x)) ∧
      ∀ j, f (τ j) (a j) = b j

end Specs.JointFoundations.FND03.Imaginary
