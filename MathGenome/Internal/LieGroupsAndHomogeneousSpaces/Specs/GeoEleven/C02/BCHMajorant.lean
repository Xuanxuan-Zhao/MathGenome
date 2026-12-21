import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHMatrixCoefficients
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

noncomputable section

namespace Specs.GeoEleven.C02.BCHMajorant

open Finset

/-- The scalar formal series for `exp(t) - 1`. -/
def expSubOne : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (n.factorial : ℝ)⁻¹

/-- The coefficients of the positive majorant
`∑ k ≥ 1, (exp(t) - 1)^k / k`. -/
def majorant (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, PowerSeries.coeff n (expSubOne ^ k) / (k : ℝ)

def majorantType := ℕ → ℝ

def nonnegExpected : Prop := ∀ n, 0 ≤ majorant n

def summableExpected : Prop :=
  ∀ r : ℝ, 0 < r → r < Real.log 2 → Summable (fun n => majorant n * r ^ n)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- A coefficient estimate in any submultiplicative matrix norm with unit norm one. -/
def boundExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (Matrix ι ι ℝ)),
    p (1 : Matrix ι ι ℝ) = 1 →
    (∀ A B : Matrix ι ι ℝ, p (A * B) ≤ p A * p B) →
    ∀ (A B : Matrix ι ι ℝ) (n : ℕ),
      p (BCHPolynomials.B n A B) ≤ majorant n * (p A + p B) ^ n

def absoluteExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (Matrix ι ι ℝ)),
    p (1 : Matrix ι ι ℝ) = 1 →
    (∀ A B : Matrix ι ι ℝ, p (A * B) ≤ p A * p B) →
    ∀ (r : ℝ), 0 < r → r < Real.log 2 →
    ∀ A B : Matrix ι ι ℝ, p A + p B ≤ r →
      Summable (fun n => p (BCHPolynomials.B n A B))

def uniformExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (Matrix ι ι ℝ)),
    p (1 : Matrix ι ι ℝ) = 1 →
    (∀ A B : Matrix ι ι ℝ, p (A * B) ≤ p A * p B) →
    ∀ r : ℝ, 0 < r → r < Real.log 2 →
      TendstoUniformlyOn
        (fun (N : ℕ) (x : Matrix ι ι ℝ × Matrix ι ι ℝ) =>
          ∑ n ∈ range N, p (BCHPolynomials.B n x.1 x.2))
        (fun x => ∑' n, p (BCHPolynomials.B n x.1 x.2))
        Filter.atTop {x | p x.1 + p x.2 ≤ r}

def tailExpected : Prop :=
  ∀ r : ℝ, 0 < r → r < Real.log 2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (p : Seminorm ℝ (Matrix ι ι ℝ)),
      p (1 : Matrix ι ι ℝ) = 1 →
      (∀ A B : Matrix ι ι ℝ, p (A * B) ≤ p A * p B) →
      ∀ A B : Matrix ι ι ℝ, p A + p B ≤ r →
        (∑' n : ℕ, p (BCHPolynomials.B (n + 4) A B)) ≤ C * (p A + p B) ^ 4

end Specs.GeoEleven.C02.BCHMajorant
