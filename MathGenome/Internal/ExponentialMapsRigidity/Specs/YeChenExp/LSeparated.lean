import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L232

open Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.LSeparated

open Base CPuzzleDef LEntries Limits LMarkedBranches Scales

/-- The distance to the nearest positive-lag mark through the prescribed time.
The zero-time case is a totalization, since the cutoff is eventually positive. -/
noncomputable def minimumReturnDistance (c : ℂ) (x : ℂ) (r : ℝ) (Q i : ℕ) : ℝ :=
  if hi : 1 ≤ i then
    (Finset.Icc 1 i).inf' ⟨i, Finset.mem_Icc.mpr ⟨hi, le_rfl⟩⟩
      (fun j => ‖rescaledLagPoint c x r Q j - rescaledLagPoint c x r Q 0‖)
  else 0

/-- Equation (23.7). The minimum return distance up to any positive effective
time has a strictly positive extended-real limit. -/
def effectiveReturnDistancesSeparated_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (_m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ i ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ i n) →
        let d n := (minimumReturnDistance c (x n) (r n)
          (orbitFirstEntryTime c r α n (x n)) (i n) : EReal)
        0 < limUnder (freeFilter U) d ∧
          Tendsto d (freeFilter U) (𝓝 (limUnder (freeFilter U) d))

end Specs.YeChenExp.LSeparated
