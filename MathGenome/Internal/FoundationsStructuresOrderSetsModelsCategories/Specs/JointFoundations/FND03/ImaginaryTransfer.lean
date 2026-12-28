import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Imaginary

open FirstOrder Cardinal JointFoundations.FND03.Sorted
universe u v w t z
namespace JointFoundations.FND03.Imaginary.Transfer
open RealComparison
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {α : Type t} {τ : α → Kind L} {n : ℕ} {σ : Fin n → Kind L}

abbrev Tuple (M : Type w) [L.Structure M] [Nonempty M] (τ : α → Kind L) :=
  Assignment (expansion L M) τ

def Inside (A : Set (Point L M)) (b : Tuple M σ) :=
  ∀ j, (⟨σ j,b j⟩ : Point L M) ∈ A

abbrev Test (τ : α → Kind L) (σ : Fin n → Kind L) :=
  Formula (signature L) (Sum.elim τ σ)

def locus (φ : Test τ σ) (b : Tuple M σ) : Set (Tuple M τ) :=
  {a | Holds (expansion L M) φ (combine a b)}

def row {I : Type w} (A : Set (Point L M)) (s : I → Tuple M σ)
    {m : ℕ} (x : Fin m → I) :
    Tuple M (Sum.elim (fun a : A => a.val.1) (fun j : Fin m × Fin n => σ j.2))
  | .inl a => a.val.2
  | .inr j => s (x j.1) j.2

def Divides (κ : Cardinal.{w}) (A : Set (Point L M)) (φ : Test τ σ) (b : Tuple M σ) :=
  ∃ (I : Type w) (_ : LinearOrder I) (_ : Infinite I), #I < κ ∧
    ∃ (s : I → Tuple M σ) (i₀ : I), (∀ i, i₀ ≤ i) ∧ s i₀ = b ∧
      (∀ m (x y : Fin m → I), StrictMono x → StrictMono y →
        Agree (row A s x) (row A s y)) ∧
      ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → I, Function.Injective j →
        ¬ ∃ a, ∀ r, a ∈ locus φ (s (j r))

def Forks (κ : Cardinal.{w}) (A : Set (Point L M)) (X : Set (Tuple M τ)) :=
  ∃ (d : ℕ) (m : Fin d → ℕ) (ρ : ∀ i, Fin (m i) → Kind L)
    (ψ : ∀ i, Test τ (ρ i)) (c : ∀ i, Tuple M (ρ i)),
    (∀ i, Divides κ A (ψ i) (c i)) ∧
    ∀ a ∈ X, ∃ i, a ∈ locus (ψ i) (c i)

variable {A B : Set (Point L M)}
def region (φ : Over A τ) : Set (Tuple M τ) := {a | φ ∈ tupleType A τ a}

def Accepts (p : Set (Over A τ)) (X : Set (Tuple M τ)) :=
  ∃ φ ∈ p, region φ ⊆ X

def Extends (p : Set (Over A τ)) (q : Set (Over B τ)) :=
  ∀ φ ∈ p, Accepts q (region φ)

def Nonforking (κ : Cardinal.{w}) (A : Set (Point L M)) (q : Set (Over B τ)) :=
  ∀ φ ∈ q, ¬ Forks κ A (region φ)

abbrev Global (M : Type w) [L.Structure M] [Nonempty M] (τ : α → Kind L) :=
  Set (Over (Set.univ : Set (Point L M)) τ)

def Extension (κ : Cardinal.{w}) (p : Set (Over A τ)) (q : Global M τ) :=
  complete Set.univ τ q ∧ Extends p q ∧ Nonforking κ A q

def Definitions (p : Set (Over A τ)) (q : Global M τ) :=
  ∀ {n : ℕ} {σ : Fin n → Kind L} (φ : Test τ σ),
    (∃ ψ : Over A σ, ∀ b : Tuple M σ, Inside A b →
      (b ∈ region ψ ↔ Accepts p (locus φ b))) ∧
    ∀ ψ : Over A σ, (∀ b : Tuple M σ, Inside A b →
      (b ∈ region ψ ↔ Accepts p (locus φ b))) →
      ∀ b : Tuple M σ, b ∈ region ψ ↔ Accepts q (locus φ b)

def imageBase {N : Sorted.Model.{max u v,max u v,z} (signature L)}
    (f : Sorted.Map N (expansion L M)) : Set (Point L M) :=
  {b | ∃ x, f b.1 x = b.2}
end JointFoundations.FND03.Imaginary.Transfer

open JointFoundations.FND03 JointFoundations.FND03.Imaginary
open JointFoundations.FND03.Imaginary.Transfer
namespace Specs.JointFoundations.FND03.Imaginary.Transfer

def globalExtension_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → Stable_value T →
    ∀ {A : Set (Point L M)}, HasCardinalLT A κ →
    ∀ {α : Type t} {τ : α → Kind L} {p : Set (Over A τ)}, complete A τ p →
    ∃ q : Global M τ, Extension κ p q

def localCharacter_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → Stable_value T →
    ∀ {B : Set (Point L M)}, HasCardinalLT B κ →
    ∀ {m : ℕ} {τ : Fin m → Kind L} {p : Set (Over B τ)}, complete B τ p →
    ∃ A : Set (Point L M), A ⊆ B ∧ #A ≤ lift.{w} (tau_value L) ∧
      ∀ {n : ℕ} {σ : Fin n → Kind L} (φ : Test τ σ) (b : Tuple M σ),
        Inside B b → Accepts p (locus φ b) → ¬ Divides κ A φ b

def modelStationarity_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → Stable_value T →
    ∀ {N : Sorted.Model.{max u v,max u v,z} (signature L)}
    (f : Sorted.Map N (expansion L M)), Elementary f → HasCardinalLT (Element N) κ →
    ∀ {α : Type t} {τ : α → Kind L}, HasCardinalLT α κ →
    ∀ {p : Set (Over (imageBase f) τ)}, complete (imageBase f) τ p →
    (∃! q : Global M τ, Extension κ p q) ∧
    ∀ q : Global M τ, Extension κ p q → Definitions p q

end Specs.JointFoundations.FND03.Imaginary.Transfer
