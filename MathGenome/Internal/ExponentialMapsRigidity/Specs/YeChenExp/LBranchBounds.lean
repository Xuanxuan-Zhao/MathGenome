import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

noncomputable section

open Filter Function Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.LBranchBounds

open CPuzzleDef CHeightDef CWidthDef LMarkedBranches

/-- A relative inverse history with uniform positive-lag height and branch estimates
in the common rescaled plane. -/
def HasRescaledBranchBounds (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ)
    (r H c₀ C : ℝ) (ρ : ℕ → ℝ) (h : ℕ → ℂ → ℂ) : Prop :=
  let a := rescaledLagPoint c x r q 0
  let γ := rescaledHistoryBranch r a h
  let W := relativeWidth c Γ x q m
  IsRelativeBranchHistory c Γ x q m ρ h ∧ γ 0 = id ∧
    ∀ i, 1 ≤ i → i ≤ q →
      let R := c₀ * min 1 (W i)
      let S := Base.disk a R
      lagHeight c Γ x q m i ≤ ENNReal.ofReal H ∧
      0 < R ∧ R ≤ ‖a‖ * ρ i ∧
      Base.UnivalentOn S (γ i) ∧ γ i a = rescaledLagPoint c x r q i ∧
      Set.EqOn (Scales.rescaledIterate c (fun _ => r) (fun _ => i) 0 ∘ γ i) id S ∧
      MapsTo (fun z => (r : ℂ) * γ i z) S (lagPiece c Γ x q m i) ∧
      ‖deriv (γ i) a‖ ≤ C * (‖γ i a‖ / W i) ∧
      ∀ z ∈ S, ‖γ i z - γ i a‖ ≤ ‖γ i a‖ / 2 ∧ γ i z ≠ 0

/-- Branch bounds for a history whose endpoint tends to a nonzero mark and
whose earlier marks stay at least a fixed positive multiple of the scale away from zero. -/
def rescaledBranchBounds_type : Prop :=
  ∀ {ι : Type} (L : Filter ι) (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ)
    (m : ℕ) (w : ℂ) (d : ℝ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → w ≠ 0 → 0 < d →
    ∃ H c₀ C : ℝ, 0 < H ∧ 0 < c₀ ∧ 0 < C ∧
      ∀ (r : ι → ℝ) (x : ι → ℂ) (q : ι → ℕ),
        (∀ᶠ n in L, 0 < r n) → Tendsto r L (𝓝 0) →
        Tendsto (fun n => rescaledLagPoint c (x n) (r n) (q n) 0) L (𝓝 w) →
        (∀ᶠ n in L, ∀ i, 1 ≤ i → i ≤ q n → d * r n ≤ ‖lagPoint c (x n) (q n) i‖) →
        ∀ᶠ n in L, ∃ ρ h, HasRescaledBranchBounds c Γ (x n) (q n) m (r n) H c₀ C ρ h

/-- On a marked first-entry history the same bounds hold at every positive lag,
and its return distances are all strictly positive. -/
def markedRescaledBranchBounds_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ E : Set ℂ) (m : ℕ)
    (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (α : ℝ)
    (ν : MeasureTheory.ProbabilityMeasure ℂ) (w : ℂ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → LEntries.FirstEntrySource c Γ μ E →
    Scales.IsScale U r → LEntries.IsEntryRadius c U r α →
    ∃ H c₀ C : ℝ, 0 < H ∧ 0 < c₀ ∧ 0 < C ∧
      ∀ x : ℕ → ℂ, IsMarkedEntrySequence c U r α E ν w x →
        ∀ᶠ n in Limits.freeFilter U,
          let q := LEntries.orbitFirstEntryTime c r α n (x n)
          let a := LEntries.rescaledFirstEntry c r α n (x n)
          ∃ ρ h, HasRescaledBranchBounds c Γ (x n) q m (r n) H c₀ C ρ h ∧
            ∀ j, 1 ≤ j → j ≤ q → 0 < returnDistance (rescaledHistoryBranch (r n) a h) a j

end Specs.YeChenExp.LBranchBounds
