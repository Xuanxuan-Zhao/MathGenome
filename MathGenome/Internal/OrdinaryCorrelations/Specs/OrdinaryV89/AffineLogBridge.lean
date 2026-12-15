import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Filter MeasureTheory Set
open scoped Topology

namespace OrdinaryV89.AffineLogBridgeSpec

open AffineRecords AffineModelSpec CodingRawSpec

noncomputable section

variable {k : ℕ}

def first (v : Factors k) : Fin k := ⟨0, by have := v.two_le; omega⟩

/-- The first factor's block norm on the affine record. -/
def observable (v : Factors k) (s m : ℕ) (y : Record k) : ℝ :=
  blockGowers s m (fun i => shiftedReading (first v) i y)

/-- The logarithmically weighted block norm in the raw prefix measure. -/
def windowIntegral {v : Factors k} (M : Model v) (s m : ℕ) (R : ℝ) : ℝ :=
  let P := M.prefixModel.toPrefixData
  ∫ y in P.u ⁻¹' Ioc 1 R, observable v s m y.val / P.u y ∂raw P

def logWindowStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (M : Model v) (N : ℕ → ℝ), Realizes M N →
    ∀ (s m : ℕ) (R : ℝ), 2 ≤ s → 1 ≤ m → 2 < R →
      Tendsto (fun l => ∑ n ∈ Finset.Ioc ⌊4 * N l⌋₊ ⌊R * (4 * N l)⌋₊,
        A s m (v.seq (first v)) n / (n : ℝ)) atTop (𝓝 (windowIntegral M s m R)) ∧
      windowIntegral M s m R ≤ Real.log R * Q s m (v.seq (first v)) R

def dyadicCutoff (j : ℕ) : CodingModelSpec.Cutoff := ⟨(2 : ℝ) ^ j, by positivity⟩

def dyadicSumStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (M : Model v) (s m : ℕ) (R : ℝ),
    2 ≤ s → 1 ≤ m → 2 < R →
    (∑ j ∈ Finset.Icc 1 ⌊Real.logb 2 R⌋₊,
      M.prefixModel.toPrefixData.expectation (dyadicCutoff j)
        (fun y => observable v s m y.val)) ≤ 1 + 2 * windowIntegral M s m R

end
end OrdinaryV89.AffineLogBridgeSpec
