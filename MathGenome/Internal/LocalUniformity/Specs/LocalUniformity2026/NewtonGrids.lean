import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Binomial

open scoped BigOperators

namespace LocalUniformity.NewtonGridSpec

universe u

/-- Evaluate an ordinary polynomial with vector coefficients through degree `d`. -/
def evalCoefficients {V : Type u} [AddCommGroup V] [Module ℝ V]
    (d : ℕ) (c : ℕ → V) (t : ℝ) : V :=
  ∑ j ∈ Finset.range (d + 1), t ^ j • c j

def HasDegreeAtMost {V : Type u} [AddCommGroup V] [Module ℝ V]
    (d : ℕ) (P : ℝ → V) : Prop :=
  ∃ c : ℕ → V, ∀ t, P t = evalCoefficients d c t

/-- The samples include every integer multiple of the grid spacing. -/
def GridValued {V : Type u} [AddCommGroup V] (Λ : AddSubgroup V)
    (r : ℝ) (P : ℝ → V) : Prop :=
  ∀ z : ℤ, P (r * (z : ℝ)) ∈ Λ

def integerLattice : AddSubgroup ℝ := (Int.castAddHom ℝ).range

def NewtonExpansion : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
    (Λ : AddSubgroup V) (d : ℕ) (r : ℝ) (P : ℝ → V),
    r ≠ 0 → HasDegreeAtMost d P →
      ∃ c : ℕ → V, (∀ t, P t = ∑ j ∈ Finset.range (d + 1),
        Ring.choose (t / r) j • c j) ∧
        (GridValued Λ r P ↔ ∀ j ≤ d, c j ∈ Λ)

def FirstSamples : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
    (Λ : AddSubgroup V) (d : ℕ) (r : ℝ) (P : ℝ → V),
    0 < r → HasDegreeAtMost d P →
      (GridValued Λ r P ↔ ∀ j : ℕ, j ≤ d → P (r * (j : ℝ)) ∈ Λ)

def GcdGrid : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
    (Λ : AddSubgroup V) (d m n : ℕ) (P : ℝ → V),
    0 < m → 0 < n → HasDegreeAtMost d P →
      (GridValued Λ (m.gcd n : ℝ) P ↔
        GridValued Λ (m : ℝ) P ∧ GridValued Λ (n : ℝ) P)

def ReciprocalGrids : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
    (Λ : AddSubgroup V) (d a b : ℕ) (P : ℝ → V),
    0 < a → 0 < b → a.Coprime b → HasDegreeAtMost d P →
      (GridValued Λ 1 P ↔ ∃ Q R : ℝ → V, HasDegreeAtMost d Q ∧
        HasDegreeAtMost d R ∧ GridValued Λ (a : ℝ)⁻¹ Q ∧
        GridValued Λ (b : ℝ)⁻¹ R ∧ ∀ t, P t = Q t + R t)

def CoefficientDenominators : Prop :=
  ∀ (d s b q : ℕ) (c : ℕ → Fin s → ℝ),
    0 < b → 0 < q →
    (∀ (z : ℤ) (i : Fin s),
      (b : ℝ) * evalCoefficients d c ((q : ℝ) * z) i ∈ integerLattice) →
    ∀ (j : ℕ), j ≤ d → ∀ i : Fin s,
      ((b * q ^ d * d.factorial : ℕ) : ℝ) * c j i ∈ integerLattice

def NormalizedCoefficientBound (d : ℕ) (x h A : ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ t, E (x + h * t) = evalCoefficients d c t) ∧
    ∀ j ≤ d, |c j| ≤ A

def ErrorRigidity : Prop :=
  ∀ (d m n : ℕ) (x h A : ℝ) (f Eₘ Eₙ Rₘ Rₙ : ℝ → ℝ),
    0 < m → 0 < n → 1 ≤ A →
    (max 16 ((d : ℝ) + 3)) * A * (m.lcm n : ℝ) ≤ h →
    HasDegreeAtMost d f → HasDegreeAtMost d Eₘ → HasDegreeAtMost d Eₙ →
    HasDegreeAtMost d Rₘ → HasDegreeAtMost d Rₙ →
    (∀ t, f t = Eₘ t + Rₘ t) → (∀ t, f t = Eₙ t + Rₙ t) →
    GridValued integerLattice (m : ℝ) Rₘ → GridValued integerLattice (n : ℝ) Rₙ →
    NormalizedCoefficientBound d x h A Eₘ → NormalizedCoefficientBound d x h A Eₙ →
    (∃ k : ℤ, ∀ t, Eₘ t - Eₙ t = (k : ℝ)) ∧
      GridValued integerLattice (m.gcd n : ℝ) Rₘ

end LocalUniformity.NewtonGridSpec
