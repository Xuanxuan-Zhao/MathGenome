import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Primary
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Support

namespace Specs.JointGeometry.Purity

open Residual
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

def residualChartRegularType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (G : List (S K n)) (i : ℕ),
    IsSMulRegular (A G i) (Ideal.Quotient.mk (I G i) (t K n))

def residualPureType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (_ : Admissible d V G) {i : ℕ} (_ : i ≤ G.length)
    (_ : i ≤ n + 1) (p : Ideal (S K n)),
    p ∈ associatedPrimes (S K n) (A G i) →
      p ∈ (I G i).minimalPrimes ∧ t K n ∉ p ∧
      ringKrullDim (S K n ⧸ p) = ((n + 1 - i : ℕ) : WithBot ℕ∞)

def cutHomogeneousType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (_ : Admissible d V G) (j : Fin G.length),
    (cutIdeal G j).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)

def cutPureMinimalType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (_ : Admissible d V G) (j : Fin G.length)
    (_ : j.val ≤ n) (p : Ideal (S K n)),
    p ∈ (cutIdeal G j).minimalPrimes →
      ringKrullDim (S K n ⧸ p) = ((n - j.val : ℕ) : WithBot ℕ∞)

def cutEmbeddedOnHyperplaneType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (_ : Admissible d V G) (j : Fin G.length)
    (p : Ideal (S K n)),
    p ∈ associatedPrimes (S K n) (B G j) →
    p ∉ (cutIdeal G j).minimalPrimes → t K n ∈ p

def cutResidualQuotientType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (G : List (S K n)) (j : Fin G.length)
    (s : Finset (Ideal (B G j))), IsDecomposition (cutIdeal G j) s →
    (P (Ideal.Quotient.mk (cutIdeal G j) (t K n)) s).comap
      (Ideal.Quotient.mk (cutIdeal G j)) = I G (j.val + 1)

/-- The pointwise height bound gives codimension at least two in the preceding
residual ring, and permits empty support. -/
def discardedSupportType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (_ : Admissible d V G) (j : Fin G.length)
    (s : Finset (Ideal (B G j))), IsDecomposition (cutIdeal G j) s →
    let Cj := C (Ideal.Quotient.mk (cutIdeal G j) (t K n)) s
    ∀ p : PrimeSpectrum (B G j), p ∈ Module.support (B G j) Cj →
      Ideal.Quotient.mk (cutIdeal G j) (t K n) ∈ p.asIdeal ∧
      2 ≤ ((p.asIdeal.comap (Ideal.Quotient.mk (cutIdeal G j))).map
        (Ideal.Quotient.mk (I G j.val))).height

end Specs.JointGeometry.Purity
