import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImaginaryTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.NoOrder
open FirstOrder Cardinal JointFoundations.FND03.Sorted
universe u v w t
namespace JointFoundations.FND03.Imaginary.RealComparison
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {n m : ℕ} {σ : Fin n → Kind L} {α : Type t}

abbrev reals (L : Language) (α : Type*) : α → Kind L := fun _ => .real

def combine {β : Type*} {τ : α → Kind L} {ρ : β → Kind L}
    (a : Assignment (expansion L M) τ) (b : Assignment (expansion L M) ρ) :
    Assignment (expansion L M) (Sum.elim τ ρ)
  | .inl i => a i
  | .inr i => b i

abbrev Test (L : Language) (α : Type*) {n : ℕ} (σ : Fin n → Kind L) :=
  Formula (signature L) (Sum.elim (reals L α) σ)

def instanceHolds (p : Test L α σ) (a : α → M) (b : Assignment (expansion L M) σ) :=
  Holds (expansion L M) p (combine (τ := reals L α) a b)

def block {I : Type*} (A : Set M) (s : I → Assignment (expansion L M) σ)
    (x : Fin m → I) :
    Assignment (expansion L M) (Sum.elim (reals L A) (fun j : Fin m × Fin n => σ j.2))
  | .inl a => a.val
  | .inr j => s (x j.1) j.2

def Indisc {I : Type*} [LinearOrder I] (A : Set M)
    (s : I → Assignment (expansion L M) σ) :=
  ∀ (k : ℕ) (x y : Fin k → I), StrictMono x → StrictMono y →
    Agree (block A s x) (block A s y)

def Divides (κ : Cardinal.{w}) (A : Set M) (p : Test L α σ)
    (b : Assignment (expansion L M) σ) :=
  ∃ (I : Type w) (_ : LinearOrder I) (_ : Infinite I), #I < κ ∧
    ∃ (s : I → Assignment (expansion L M) σ) (i₀ : I), (∀ i, i₀ ≤ i) ∧ s i₀ = b ∧
      Indisc A s ∧ ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → I, Function.Injective j →
        ¬ ∃ a : α → M, ∀ r, instanceHolds p a (s (j r))

def Forks (κ : Cardinal.{w}) (A : Set M) (p : Test L α σ)
    (b : Assignment (expansion L M) σ) :=
  ∃ (d : ℕ) (m : Fin d → ℕ) (ρ : ∀ i, Fin (m i) → Kind L)
    (q : ∀ i, Test L α (ρ i)) (c : ∀ i, Assignment (expansion L M) (ρ i)),
    (∀ i, Divides κ A (q i) (c i)) ∧
    ∀ a, instanceHolds p a b → ∃ i, instanceHolds (q i) a (c i)

def Matches (φ : L.Formula (α ⊕ Fin n)) (p : Test L α (reals L (Fin n))) (M : Type w)
    [L.Structure M] [Nonempty M] :=
  ∀ (a : α → M) (b : Fin n → M), φ.Realize (Sum.elim a b) ↔ instanceHolds p a b

end JointFoundations.FND03.Imaginary.RealComparison
open JointFoundations.FND03.Imaginary JointFoundations.FND03.Imaginary.RealComparison
namespace Specs.JointFoundations.FND03.Imaginary

def intersection_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, lift.{w} (tau_value L) < lift.{max u v} κ →
    IsSaturated_value L M κ → IsStronglyHomogeneous_value L M κ →
    ∀ A : Set (Point L M), HasCardinalLT A κ → ∀ b : Point L M,
    b ∈ closure A ↔ ∀ (N : JointFoundations.FND03.Sorted.Model.{max u v,max u v,max u v w} (signature L))
      (f : Map N (expansion L M)), Elementary f → HasCardinalLT (Element N) κ →
      MapsInto f A → ∃ x, f b.1 x = b.2

def bound_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set (Point L M)), #(closure A) ≤ #A + lift.{w} (tau_value L)

def stableExpansion_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory},
  CompleteWithInfiniteModel_value T → Stable_value T →
  ∀ {m n : ℕ} (τ : Fin m → Kind L) (σ : Fin n → Kind L)
    (p : Formula (signature L) (Sum.elim τ σ)),
  ¬ ∀ k : ℕ, ∃ (M : Language.Theory.ModelType.{u,v,max u v} T)
    (a : Fin k → Assignment (expansion L M) τ) (b : Fin k → Assignment (expansion L M) σ),
    ∀ i j, Holds (expansion L M) p (combine (a i) (b j)) ↔ i < j

def stableTypeBound_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory},
  CompleteWithInfiniteModel_value T → Stable_value T →
  ∃ κ : Cardinal.{max u v}, max (tagged (signature L)).card ℵ₀ ≤ κ ∧
    ∀ (M : Language.Theory.ModelType.{u,v,max u v} T) (A : Set (Point L M)), #A ≤ κ →
      ∀ s : Kind L, #{p : Set (OneFormula (expansion L M) A s) //
        CompleteType (expansion L M) A s p} ≤ κ

def compareReal_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, ℵ₀ < κ → IsSaturated_value L M κ → IsStronglyHomogeneous_value L M κ →
    ∀ A : Set M, #A < κ → ∀ (α : Type t) (n : ℕ),
    (∀ φ : L.Formula (α ⊕ Fin n), ∃ p, Matches φ p M) ∧
    (∀ p : Test L α (reals L (Fin n)), ∃ φ, Matches φ p M) ∧
    ∀ φ p, Matches (L := L) (α := α) (n := n) φ p M → ∀ b : Fin n → M,
      (DividesOver_value L κ A φ b ↔ Divides κ A p b) ∧
      (ForksOver_value L κ A φ b ↔ Forks κ A p b)
end Specs.JointFoundations.FND03.Imaginary
