import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Centred

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.CentredLimitsSpec

open OrdinaryV89 (ArithmeticSequence A)
open OrdinaryV89.AffinePredictionSpec (AdmissibleB)
open VaryingRecordsSpec (Model Realizes factorsOfPhases)

noncomputable section

variable {k : ℕ}

/-- The one-site mean of the first factor in a row. -/
def firstMean (hk : 2 ≤ k) (N : ℕ) (a : Fin k → Phase) : ℂ :=
  Phase.mean N (a ⟨0, by omega⟩).toArithmeticSequence

/-- The arithmetic correlation with one half-centred factor at the normalized shift. -/
def rowCorrelation (hk : 2 ≤ k) (N : ℕ) (a : Fin k → Phase) (h : Fin k → ℤ) : ℂ :=
  Phase.mean N fun n =>
    ((a ⟨0, by omega⟩ n : ℂ) - firstMean hk N a) / 2 *
      ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (a j).zeroExtend ((n : ℤ) + h j)

/-- Half the prefix average of the local cube norm of the centred first factor. -/
def rowShortNorm (hk : 2 ≤ k) (N : ℕ) (a : Fin k → Phase) (B m : ℕ) : ℝ :=
  let b : ArithmeticSequence := fun n => (a ⟨0, by omega⟩ n : ℂ) - firstMean hk N a
  (∑ n ∈ Finset.Icc 1 (4 * B * N), A k m b n) / (4 * B * N : ℕ) / 2

def centredLimitsStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (a : ℕ → Fin k → Phase) (N : ℕ → ℕ)
    (M : Model k hk) (h : Fin k → ℤ) (μ γ : ℂ),
    (∀ j, Phase.PrimeConvergence (fun l => a l j)) →
    Function.Injective h →
    (∀ j : Fin k, j.val = 0 → h j = 0) →
    Realizes M (fun l => factorsOfPhases hk (a l)) N →
    Tendsto (fun l => firstMean hk (N l) (a l)) atTop (𝓝 μ) →
    Tendsto (fun l => rowCorrelation hk (N l) (a l) h) atTop (𝓝 γ) →
    γ ≠ 0 →
    CentredSpec.correlation M μ h = γ ∧
      ∀ (m B : ℕ) (_ : 1 ≤ m) (hB : AdmissibleB B),
        Tendsto (fun l => rowShortNorm hk (N l) (a l) B m) atTop
          (𝓝 (CentredSpec.shortNormMean M μ B hB m))

end

end ShiftLimits.CentredLimitsSpec
