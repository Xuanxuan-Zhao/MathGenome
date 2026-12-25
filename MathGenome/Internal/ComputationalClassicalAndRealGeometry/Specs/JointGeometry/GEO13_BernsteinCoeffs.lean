import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.Polynomial.Bernstein

open scoped BigOperators
open Filter MvPolynomial
open scoped Topology

noncomputable section

namespace JointGeometry.Bernstein

/-- The tensor Bernstein polynomial, formed by sampling on the grid of the unit cube. -/
def tensor {ι : Type*} [Fintype ι] (m : ℕ) (h : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ := by
  classical
  exact
    ∑ k : ι → Fin (m + 1), C (eval (fun i => ((k i : ℕ) : ℝ) / m) h) *
      ∏ i, Polynomial.aeval (X i) (bernsteinPolynomial ℝ m (k i))

namespace Specs

def fallingMoment : Prop :=
  ∀ m s : ℕ,
    (∑ k ∈ Finset.range (m + 1),
      (k.descFactorial s : Polynomial ℝ) * bernsteinPolynomial ℝ m k) =
    (m.descFactorial s : Polynomial ℝ) * Polynomial.X ^ s

def monomialFormula : Prop :=
  ∀ {ι : Type} [Fintype ι] (d : ι →₀ ℕ) {m : ℕ}, 0 < m →
    tensor m (monomial d (1 : ℝ)) =
      ∏ i, ∑ s ∈ Finset.range (d i + 1),
        C ((Nat.stirlingSecond (d i) s : ℝ) * (m.descFactorial s : ℝ) / (m : ℝ) ^ d i) *
          X i ^ s

def coordinateBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (h : MvPolynomial ι ℝ) {m : ℕ}, 0 < m →
    ∀ i, (tensor m h).degreeOf i ≤ h.degreeOf i

def coefficientLimit : Prop :=
  ∀ {ι : Type} [Fintype ι] (h : MvPolynomial ι ℝ) (d : ι →₀ ℕ),
    Tendsto (fun m => (tensor m h).coeff d) atTop (𝓝 (h.coeff d))

def linearLimit : Prop :=
  ∀ {ι : Type} [Fintype ι] (h : MvPolynomial ι ℝ) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ),
    Tendsto (fun m => L (tensor m h)) atTop (𝓝 (L h))

def affineLimit : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (h : MvPolynomial ι ℝ)
    (b : ι → ℝ) (A : ι → κ → ℝ) (L : MvPolynomial κ ℝ →ₗ[ℝ] ℝ),
    let S := aeval (fun i => C (b i) + ∑ j, C (A i j) * X j)
    Tendsto (fun m => L (S (tensor m h))) atTop (𝓝 (L (S h)))

end Specs
end JointGeometry.Bernstein
