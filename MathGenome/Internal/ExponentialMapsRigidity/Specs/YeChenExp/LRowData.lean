import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordChart
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMarkedBranches

/-! Fixed-accuracy return rows for §25. -/

noncomputable section

open Filter Function Set

namespace Specs.YeChenExp.LRowData

abbrev IsRecordRow_type :=
  ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℝ → Set ℂ →
    MeasureTheory.ProbabilityMeasure ℂ → ℂ → ℕ → ℝ → ℂ → ℝ →
    (ℕ → ℕ) → (ℕ → ℕ) → Set ℂ → ℕ → (ℕ → ℂ) →
    (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℂ → ℂ) → Prop

/-- The conditions at accuracy `h` and center `w` before orienting the annulus.
The fixed row data are `s`, `ξ` and `β`. The original first-entry sequence
`x` selects the branches, with relative domain radii `ρ` and representatives `g`
at base depth `m`. A competing orbit segment may have any length and its
endpoint need not be a first entry. -/
def IsRecordRow : IsRecordRow_type :=
    fun c U r α E ν w h s ξ β p T Γ m x ρ g =>
  1 ≤ h ∧ Scales.IsScale U r ∧
  LMarkedBranches.IsMarkedEntrySequence c U r α E ν w x ∧
  0 < α ∧ ‖w‖ = α ∧ 0 < s ∧
  (ξ = w / (α : ℂ) ∨ ξ = -(w / (α : ℂ))) ∧
  β ∈ Icc (0 : ℝ) 1 ∧ (h : ℝ) * s < 1 / (h : ℝ) ∧
  T ∈ Scales.effectiveTimes c U r ∧
  ∀ᶠ n in Limits.freeFilter U,
    let ε : ℝ := 1 / (h : ℝ)
    let Q := LEntries.orbitFirstEntryTime c r α n (x n)
    let a := LEntries.rescaledFirstEntry c r α n (x n)
    let yT := CPuzzleDef.lagPoint c (x n) Q (T n)
    let chart := LRecordChart.recordChart (r n) s w ξ
    let invChart := LRecordChart.recordChartInv (r n) s w ξ
    let γT := LMarkedBranches.rescaledHistoryBranch (r n) a (g n) (T n)
    0 < p n ∧ p n < T n ∧ T n ≤ Q ∧
    Exp.b c (T n) / ENNReal.ofReal (r n) < ENNReal.ofReal ε ∧
    LMarkedBranches.IsRelativeBranchHistory c Γ (x n) Q m (ρ n) (g n) ∧
    ‖invChart yT - Complex.I * (β : ℂ)‖ ≤ ε ∧
    LRecordChart.RecordChartBounds c α (r n) s w (T n) yT ε ∧
    ∀ Z : ℂ, ‖Z‖ ≤ (h : ℝ) →
      ‖LRecordChart.recordChartIterate c (r n) s w ξ (p n) Z - (Z + Complex.I)‖ ≤ ε ∧
      ‖LRecordChart.recordChartIterate c (r n) s w ξ (T n) Z -
        (Z - Complex.I * (β : ℂ))‖ ≤ ε ∧
      chart Z / (r n : ℂ) ∈ Base.disk a (‖a‖ * ρ n (T n)) ∧
      ‖invChart ((r n : ℂ) * γT (chart Z / (r n : ℂ))) - (Z + Complex.I * (β : ℂ))‖ ≤ ε ∧
      ∀ (x' : ℂ) (Q' : ℕ), x' ∈ E →
        (∀ i ≤ Q', α * r n / 2 ≤ ‖CPuzzleDef.lagPoint c x' Q' i‖) →
        CPuzzleDef.lagPoint c x' Q' 0 = chart Z →
        T n ≤ Q' ∧ CPuzzleDef.lagPoint c x' Q' (T n) / (r n : ℂ) = γT (chart Z / (r n : ℂ))

end Specs.YeChenExp.LRowData
