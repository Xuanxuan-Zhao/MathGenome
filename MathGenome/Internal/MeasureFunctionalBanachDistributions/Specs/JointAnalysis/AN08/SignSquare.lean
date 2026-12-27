import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Specs.JointAnalysis.AN08.SignSquare
open Rademacher SignLaw
universe u

def squareType := ∀ {α : Type u} [MeasurableSpace α] {μ : Measure α}
  {p : ℝ≥0∞} {N : ℕ}, (Fin N → Lp ℝ p μ) → α → ℝ

def square {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {N : ℕ} (x : Fin N → Lp ℝ p μ) (t : α) : ℝ :=
  Real.sqrt (∑ i, (x i t)^2)

def boundsType : Prop :=
  ∃ A : ℝ, 0 < A ∧
    (∀ (N : ℕ) (a : Fin N → ℝ), A * Real.sqrt (∑ i, a i ^ 2) ≤ moment 1 (signSum a)) ∧
    ∀ {α : Type u} [MeasurableSpace α] {μ : Measure α}
      {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ → ∀ {N : ℕ} (x : Fin N → Lp ℝ p μ),
      MemLp (square x) p μ ∧
      A * lpNorm (square x) p μ ≤ quadraticMean x ∧
      (p ≤ 2 → quadraticMean x ≤ lpNorm (square x) p μ ∧
        lpNorm (square x) p μ ≤ listNorm p.toReal x ∧
        listNorm 2 x ≤ lpNorm (square x) p μ)

end Specs.JointAnalysis.AN08.SignSquare
