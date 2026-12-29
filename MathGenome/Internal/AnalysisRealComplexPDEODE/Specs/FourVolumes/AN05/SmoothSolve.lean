import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Weighted
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Complex.Order

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ContDiff ComplexOrder
namespace FourVolumes.AN05.SmoothSolve

variable {n q : ℕ}

/-- Hermitian order on the scalar quadratic form. -/
def HessianLower (φ : Cn n → ℝ) (z : Cn n) : Prop :=
  ∀ w : Cn n, (↑(∑ j, ‖w j‖ ^ 2) : ℂ) ≤ leviForm φ z w

def BoundaryLevi (G : Set (Cn n)) (r : Cn n → ℝ) : Prop :=
  ∀ z ∈ frontier G, ∀ w : Cn n,
    (∑ j, partialZ j (fun x => (r x : ℂ)) z * w j) = 0 →
    0 ≤ (leviForm r z w).re

def energy {G : Set (Cn n)} {φ : Cn n → ℝ} (v : WeightedL2 G φ (q+1)) : ℝ :=
  ∫ z, (inner ℂ (v z) (hessianOperator q φ z (v z))).re ∂weightedMeasure G φ

def inverseEnergy {G : Set (Cn n)} {φ : Cn n → ℝ} (f : WeightedL2 G φ (q+1)) : ℝ :=
  ∫ z, (inner ℂ (f z) ((hessianOperator q φ z).inverse (f z))).re ∂weightedMeasure G φ

namespace Expected

def lower : Prop :=
  ∀ {n q : ℕ} {φ : Cn n → ℝ} {z : Cn n}, HessianLower φ z →
    ∀ v : AntiFiber n (q+1),
      Complex.ofReal (((q : ℝ) + 1) * ‖v‖ ^ 2) ≤ inner ℂ v (hessianOperator q φ z v)

def mixed : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (φ : Cn n → ℝ),
    Bornology.IsBounded (Ω : Set (Cn n)) →
    (∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z) →
    (∀ z ∈ Ω, HessianLower φ z) →
    ∀ f v : WeightedL2 Ω φ (q+1),
      ‖inner ℂ f v‖ ^ 2 ≤ inverseEnergy f * energy v

def graphEstimate : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (r φ : Cn n → ℝ),
    q + 1 ≤ n → Bornology.IsBounded (Ω : Set (Cn n)) →
    IsDefiningFunction ∞ Ω r → BoundaryLevi Ω r →
    (∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z) →
    (∀ z ∈ Ω, HessianLower φ z) →
    ∀ (v : WeightedL2 Ω φ (q+1)) (a : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+2)),
    (v,a) ∈ (hilbertDelBarAdjoint Ω φ q).graph →
    (v,b) ∈ (maximalDelBar Ω φ (q+1)).graph →
    energy v ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2

def solve : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (r φ : Cn n → ℝ),
    q + 1 ≤ n → Bornology.IsBounded (Ω : Set (Cn n)) →
    IsDefiningFunction ∞ Ω r → BoundaryLevi Ω r →
    (∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z) →
    (∀ z ∈ Ω, HessianLower φ z) →
    ∀ f : WeightedL2 Ω φ (q+1), (f,0) ∈ maximalGraph Ω φ (q+1) →
    ∃ u : WeightedL2 Ω φ q, (u,f) ∈ maximalGraph Ω φ q ∧ ‖u‖ ^ 2 ≤ inverseEnergy f

end Expected
end FourVolumes.AN05.SmoothSolve
