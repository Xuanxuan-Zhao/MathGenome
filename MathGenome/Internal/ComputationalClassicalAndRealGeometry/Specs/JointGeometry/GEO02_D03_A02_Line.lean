import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Filtration
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Induction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_CM

namespace Specs.JointGeometry.Line

open Residual
open GEO02.Filtration (localLength)
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Equation (5), with decompositions indexed by the zero-based indices in the prefix. -/
def ExceptionalPattern {K : Type u} [Field K] {n : ℕ} (G : List (S K n))
    (j : Fin G.length) (s : ∀ i : Fin G.length, Finset (Ideal (B G i))) : Prop :=
  (∀ i : Fin G.length, i.val ≤ j.val → IsDecomposition (cutIdeal G i) (s i)) ∧
  (∀ i : Fin G.length, i.val < j.val → k (cutIdeal G i) (s i) = 0) ∧
  k (cutIdeal G j) (s j) = 1

/-- The two homogeneous coordinates of the cone over a projective line.
Agreement of all graded pieces identifies the embedding as linear. -/
def HasLineCoordinates {K : Type u} [Field K] {n : ℕ} (p : Ideal (S K n)) : Prop :=
  ∃ e : MvPolynomial (Fin 2) K ≃ₐ[K] (S K n ⧸ p),
    ∀ m : ℕ, (MvPolynomial.homogeneousSubmodule (Fin 2) K m).map e.toLinearMap =
      (degreePiece K n m).map (Ideal.Quotient.mkₐ K p).toLinearMap

def degreeOneLineType : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K] {n : ℕ} (p : Ideal (S K n)) [p.IsPrime],
    p.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) →
    ringKrullDim (S K n ⧸ p) = (2 : WithBot ℕ∞) →
    degree (Ideal.Quotient.mkₐ K p) = 1 → HasLineCoordinates p

/-- The cut in (5) is the unsaturated proper complete intersection. -/
def exceptionalCompleteIntersectionType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, 2 ≤ n → 3 ≤ d → Admissible d V G →
    ∀ (j : Fin G.length) (s : ∀ i : Fin G.length, Finset (Ideal (B G i))),
    j.val + 2 = n → ExceptionalPattern G j s →
    (∀ i ≤ j.val, I G i = J G i) ∧
    cutIdeal G j = J G (n - 1) ∧
    RingTheory.Sequence.IsRegular (S K n) (G.take (n - 1)) ∧
    ringKrullDim (B G j) = (2 : WithBot ℕ∞)

def exceptionalLineType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, 2 ≤ n → 3 ≤ d → Admissible d V G →
    ∀ (j : Fin G.length) (s : ∀ i : Fin G.length, Finset (Ideal (B G i))),
    j.val + 2 = n → ExceptionalPattern G j s →
    let H := cutIdeal G j
    let τ := Ideal.Quotient.mk H (t K n)
    ∃ D : Ideal (B G j), D ∈ s j ∧ D.IsPrime ∧ IsIsolated (s j) D ∧ τ ∈ D ∧
      (∀ E ∈ s j, τ ∈ E.radical ↔ E = D) ∧
      Q τ (s j) = D ∧
      (∃ p : PrimeSpectrum (S K n), p.asIdeal = D.comap (Ideal.Quotient.mk H) ∧
        localLength (M := B G j) p = 1 ∧ degree (Ideal.Quotient.mkₐ K p.asIdeal) = 1 ∧
        HasLineCoordinates p.asIdeal) ∧
      P τ (s j) = Module.annihilator (B G j) D ∧
      (Module.annihilator (B G j) D).comap (Ideal.Quotient.mk H) = I G (n - 1)

end Specs.JointGeometry.Line
