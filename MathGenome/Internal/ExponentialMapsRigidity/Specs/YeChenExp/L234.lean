import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L232
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordPair

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.L234

open CPuzzleDef CWidthDef LEntries LMarkedBranches Limits Scales

/-- The record-distance chart in the original plane. -/
def recordChart (r s : ℝ) (w ξ z : ℂ) : ℂ :=
  (r : ℂ) * (w + (s : ℂ) * ξ * z)

/-- The inverse coordinate of the record-distance chart. -/
def recordCoordinate (r s : ℝ) (w ξ z : ℂ) : ℂ :=
  (z / (r : ℂ) - w) / ((s : ℂ) * ξ)

/-- Lemma 23.4 and the uniform bounds used in (24.2) and (24.3). -/
def consecutiveRecordTranslations_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ V : FreeUltrafilter,
      let F := jointFilter (freeFilter V) (freeFilter U)
      let Q n := orbitFirstEntryTime c r α n (x n)
      let a n := rescaledFirstEntry c r α n (x n)
      let y n j := lagPoint c (x n) (Q n) j
      let Y n j := rescaledLagPoint c (x n) (r n) (Q n) j
      let Δ n j := ‖Y n j - a n‖
      ∃ (p T : ℕ × ℕ → ℕ) (s : ℕ → ℝ) (ξ : ℂ) (β : ℝ),
        (∀ h, (fun n => p (h, n)) ∈ effectiveTimes c U r ∧
          (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
          ∀ᶠ n in freeFilter U,
            1 ≤ p (h, n) ∧ p (h, n) < T (h, n) ∧ T (h, n) ≤ Q n ∧
            (∀ j, 1 ≤ j → j < p (h, n) → Δ n (p (h, n)) < Δ n j) ∧
            (∀ j, 1 ≤ j → j < T (h, n) → Δ n (T (h, n)) < Δ n j ∧
              Δ n (p (h, n)) ≤ Δ n j)) ∧
        (∀ h, 0 < s h ∧
          Tendsto (fun n => Δ n (p (h, n))) (freeFilter U) (𝓝 (s h))) ∧
        Tendsto s atTop (𝓝 0) ∧
        (let e (k : ℕ × ℕ) := relativeWidth c Γ (x k.2) (Q k.2) m (T k)
         Tendsto (fun k => (Exp.b c (T k)).toReal / r k.2) F (𝓝 0) ∧
         Tendsto e F (𝓝 0) ∧ Tendsto (fun k => s k.1 / e k) F (𝓝 0)) ∧
        (ξ = w / (α : ℂ) ∨ ξ = -(w / (α : ℂ))) ∧ β ∈ Icc (0 : ℝ) 1 ∧
        (let M (j : ℕ × ℕ → ℕ) (k : ℕ × ℕ) (z : ℂ) :=
           recordCoordinate (r k.2) (s k.1) w ξ
             ((Exp.f c)^[j k] (recordChart (r k.2) (s k.1) w ξ z))
         TendstoLocallyUniformlyOn (M p) (fun z => z + Complex.I) F univ ∧
         TendstoLocallyUniformlyOn (M T) (fun z => z - Complex.I * (β : ℂ)) F univ ∧
         Tendsto (fun k => recordCoordinate (r k.2) (s k.1) w ξ (y k.2 (T k)))
           F (𝓝 (Complex.I * (β : ℂ)))) ∧
        (∀ ε > (0 : ℝ), ∀ᶠ k in F, ∀ j, 1 ≤ j → j < T k →
          (1 - ε) * s k.1 ≤ Δ k.2 j ∧ (1 - ε) * s k.1 ≤ ‖Y k.2 j - w‖) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ k in F, ∀ j ≤ T k,
          α - ε * s k.1 ≤ ‖Y k.2 j‖ ∧
          α - ε * s k.1 ≤ ‖rescaledIterate c r (fun _ => j) k.2 w‖

end Specs.YeChenExp.L234
