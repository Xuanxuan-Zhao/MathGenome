import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInfimum

open Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.L232

open Base CWidthDef LEntries Limits LMarkedBranches Scales

/-- The minimum modulus of the forward orbit through time `i`, including time zero,
in the plane rescaled by `r n`. -/
noncomputable def forwardMinimum (c : ℂ) (r : ℕ → ℝ) (n i : ℕ) (z : ℂ) : ℝ :=
  (Finset.range (i + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ i)⟩
    (fun j => ‖rescaledIterate c r (fun _ => j) n z‖)

/-- Lemma 23.2 for a marked first-entry history at a fixed base depth. -/
def positiveWidthsZeroInfimum_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      let l := freeFilter U
      let Q n := orbitFirstEntryTime c r α n (x n)
      let a n := rescaledFirstEntry c r α n (x n)
      let W n i := relativeWidth c Γ (x n) (Q n) m i
      let I := {i ∈ effectiveTimes c U r | ∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ Q n}
      let L (i : ℕ → ℕ) := limUnder l (fun n => (W n (i n) : EReal))
      Tendsto (fun n => W n (Q n)) l (𝓝 0) ∧
      (∀ i ∈ I, 0 < L i ∧ Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 (L i))) ∧
      (⨅ i : I, L i) = 0 ∧
      ∀ i ∈ effectiveTimes c U r,
        (∀ᶠ n in l, i n < Q n) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in l, ∀ j ≤ i n,
          UnivalentOn (disk w ρ) (rescaledIterate c r (fun _ => j) n)) ∧
        α ≤ l.liminf (fun n => forwardMinimum c r n (i n) (a n)) ∧
        α ≤ l.liminf (fun n => forwardMinimum c r n (i n) w)

end Specs.YeChenExp.L232
