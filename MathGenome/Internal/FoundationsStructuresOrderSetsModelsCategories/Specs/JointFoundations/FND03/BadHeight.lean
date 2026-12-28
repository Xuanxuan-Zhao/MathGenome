import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Unary
import Mathlib.Topology.Order.LeftRightNhds

open Set FirstOrder Filter
open scoped Topology
universe u v w
namespace JointFoundations.FND03.Planar
variable {M : Type w} [LinearOrder M] (Y : Set (M × M))

/-- Delete the least element of each nonempty finite fiber n times. -/
def rest : ℕ → M → Set M
  | 0, x => {y | (x,y) ∈ Y}
  | n+1, x => {y | y ∈ rest n x ∧ ∃ z ∈ rest n x, z < y}

def dom (n : ℕ) := {x | (rest Y n x).Nonempty}

/-- Zero-based sorted branches, with arbitrary fallback off the domain. -/
noncomputable def branch (n : ℕ) (x : M) : M := by
  classical
  exact if h : ∃ y, IsLeast (rest Y n x) y then h.choose else x

variable [TopologicalSpace M]
def Stable (n : ℕ) (a : M) : Prop :=
  ∀ᶠ x in 𝓝 a, x ∈ dom Y n ∧ ContinuousAt (branch Y n) x

def Initial (k : ℕ) (a : M) : Prop := ∀ i < k, Stable Y i a

def low (a : M) : Prop := ∃ r, ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y → r ≤ y
def high (a : M) : Prop := ∃ r, ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y → y ≤ r

def slice (l r x y : M) := (x,y) ∈ Y ∧ l < y ∧ y < r

def localGraph (a b : M) : Prop :=
  ∃ l r, (l < b ∧ b < r) ∧ ∃ f : M → M, f a = b ∧
    ∀ᶠ x in 𝓝 a, ContinuousAt f x ∧ ∀ y, slice Y l r x y ↔ y = f x

def clearBox (a b : M) : Prop :=
  ∃ l r, (l < b ∧ b < r) ∧ ∀ᶠ x in 𝓝 a, ∀ y, ¬ slice Y l r x y

def good (a : M) : WithBotTop M → Prop :=
  WithBotTop.rec (motive := fun _ => Prop) (low Y a)
    (fun b => clearBox Y a b ∨ localGraph Y a b) (high Y a)

def directions (a : M) : Set (Filter M) := {pure a, 𝓝[<] a, 𝓝[>] a}

def heights (k : ℕ) (a : M) : Set (WithBotTop M) :=
  {b | ∃ F ∈ directions a, dom Y k ∈ F ∧ Approaches (branch Y k) b (fun p => ∀ᶠ x in F, p x)}

end JointFoundations.FND03.Planar
open JointFoundations.FND03 JointFoundations.FND03.Planar
namespace Specs.JointFoundations.FND03

def heightTests_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {Y : Set (M × M)}, A.Definable₂ L Y →
    A.Definable₁ L (low Y) ∧ A.Definable₁ L (high Y) ∧
    A.Definable₂ L {p | clearBox Y p.1 p.2} ∧ A.Definable₂ L {p | localGraph Y p.1 p.2}

def sortedBranches_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {Y : Set (M × M)}, A.Definable₂ L Y →
    (∀ x : M, {y | (x,y) ∈ Y}.Finite) → ∀ n,
    A.Definable₁ L (dom Y n) ∧ A.Definable₂ L (UnaryGraph (dom Y n) (branch Y n)) ∧
    ∀ x ∈ dom Y n, IsLeast (rest Y n x) (branch Y n x)

def badHeight_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {Y : Set (M × M)}, A.Definable₂ L Y →
    (∀ x : M, {y | (x,y) ∈ Y}.Finite) → ∀ a : M,
    ∃ k, Initial Y k a ∧ ¬ Stable Y k a ∧
      (∀ F ∈ directions a, (∀ᶠ x in F, x ∉ dom Y k) ∨
        (dom Y k ∈ F ∧ ∃ b, Approaches (branch Y k) b (fun p => ∀ᶠ x in F, p x))) ∧
      (((∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y ↔ ∃ i < k, y = branch Y i x) ∧
        (∀ b, good Y a b)) ∨
       ∃ μ, IsLeast (heights Y k a) μ ∧ IsLeast {b | ¬ good Y a b} μ)

end Specs.JointFoundations.FND03
