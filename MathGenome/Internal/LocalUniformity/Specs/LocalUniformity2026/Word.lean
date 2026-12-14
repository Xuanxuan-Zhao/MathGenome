import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom
import Mathlib.RingTheory.Binomial

open scoped BigOperators

namespace LocalUniformity.WordSpec

noncomputable section

universe u v

variable {N : NilpotentLieGroup.{u,v}} {k : ℕ}

/-- The logarithms with coefficient of degree `d` in layer `d + j`. -/
def Shifted (F : FilteredLieGroup N k) (j : ℕ) (g : ℝ → N.G) : Prop :=
  ∃ c : Fin (k + 1) → N.Algebra,
    (∀ d : Fin (k + 1), c d ∈ F.lieLayer ((d : ℕ) + j)) ∧
    ∀ t : ℝ, g t = N.exp (∑ d : Fin (k + 1), t ^ (d : ℕ) • c d)

def difference {A G : Type*} [Add A] [Group G] (h : A) (g : A → G) : A → G :=
  fun t => g (t + h) * (g t)⁻¹

/-- The head increment is applied after the increments in the tail. -/
def differences {A G : Type*} [Add A] [Group G] : List A → (A → G) → (A → G)
  | [], g => g
  | h :: hs, g => difference h (differences hs g)

/-- Ordered from the constant term to the term indexed by `k`. -/
def taylorWord (r : ℝ) (c : Fin (k + 1) → N.G) (t : ℝ) : N.G :=
  (List.ofFn fun j : Fin (k + 1) => N.realPower (c j) (Ring.choose (t / r) (j : ℕ))).prod

def taylorWordType.{a,b} :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k : ℕ}, ℝ → (Fin (k + 1) → N.G) → ℝ → N.G

structure TaylorCoefficients (F : FilteredLieGroup N k) where
  coefficient : Fin (k + 1) → N.G
  mem_layer : ∀ j : Fin (k + 1), coefficient j ∈ F.layer (j : ℕ)

def adaptedGroupStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k),
    F.IsAdapted (fun _ => 1) ∧
    (∀ g h, F.IsAdapted g → F.IsAdapted h → F.IsAdapted (g * h)) ∧
    (∀ g, F.IsAdapted g → F.IsAdapted g⁻¹)

def affineStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k)
    (a b : ℝ) (g : ℝ → N.G), F.IsAdapted g → F.IsAdapted (fun t => g (a * t + b))

def differenceStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k)
    (j : ℕ) (h : ℝ) (g : ℝ → N.G), Shifted F j g → Shifted F (j + 1) (difference h g)

def integerExtensionStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k) (g : ℤ → N.G),
    (∀ (j : ℕ) (n : ℤ), differences (List.replicate j (1 : ℤ)) g n ∈ F.layer j) ↔
      ∃! p : ℝ → N.G, F.IsAdapted p ∧ ∀ n : ℤ, p n = g n

def integerDifferencesStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k)
    (g : ℝ → N.G), F.IsAdapted g →
    ∀ (hs : List ℤ) (n : ℤ), differences hs (fun m : ℤ => g m) n ∈ F.layer hs.length

def taylorStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k)
    (r : ℝ), 0 < r → ∀ g : ℝ → N.G, F.IsAdapted g →
      ∃! c : TaylorCoefficients F, taylorWord r c.coefficient = g

def gridStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k)
    (r : ℝ), 0 < r → ∀ (Γ : Subgroup N.G) (c : TaylorCoefficients F),
      F.OnGrid r Γ (taylorWord r c.coefficient) ↔ ∀ j, c.coefficient j ∈ Γ

def gridLayerStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k)
    (r : ℝ), 0 < r → ∀ (i : ℕ) (g : ℝ → N.G), F.IsAdapted g →
      ((∀ n : ℤ, g (r * (n : ℝ)) ∈ F.layer i) ↔ ∀ t : ℝ, g t ∈ F.layer i)

def sampledCoefficientsStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k)
    (r : ℝ), 0 < r → ∀ (Γ : Subgroup N.G) (i : ℕ) (c : TaylorCoefficients F),
    F.OnGrid r Γ (taylorWord r c.coefficient) →
    (∀ t : ℝ, taylorWord r c.coefficient t ∈ F.layer i) →
    ∀ j, c.coefficient j ∈ Γ ∧ c.coefficient j ∈ F.layer i ∧ c.coefficient j ∈ F.layer (j : ℕ)

end

end LocalUniformity.WordSpec
