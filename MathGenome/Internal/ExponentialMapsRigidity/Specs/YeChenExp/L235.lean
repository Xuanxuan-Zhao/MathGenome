import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L234
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCommonContinuation

open Filter Function MeasureTheory Set
open scoped Asymptotics Topology

namespace Specs.YeChenExp.L235

open Base CPuzzleDef CWidthDef LCommonShift LEntries Limits LMarkedBranches Scales

/-- Lemma 23.5. The hypotheses on the later record and the row scales are
the parts of Lemma 23.4 needed for the common inverse branch. The branch is
marked by the first history and chosen independently of the second history. -/
def commonInverseBranch_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (T : (ℕ × ℕ) → ℕ) (s : ℕ → ℝ),
        let l := freeFilter U
        let F := jointFilter (freeFilter V) l
        let Q (p : ℕ × ℕ) := orbitFirstEntryTime c r α p.2 (x p.2)
        let Y (p : ℕ × ℕ) := rescaledLagPoint c (x p.2) (r p.2) (Q p)
        let e (p : ℕ × ℕ) := relativeWidth c Γ (x p.2) (Q p) m (T p)
        (∀ h, (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
          ∀ᶠ n in l, 1 ≤ T (h, n) ∧ T (h, n) ≤ Q (h, n)) →
        (∀ h, 0 < s h) → Tendsto s atTop (𝓝 0) →
        Tendsto e F (𝓝 0) → Tendsto (fun p => s p.1 / e p) F (𝓝 0) →
        ∃ (ρ : ℝ) (γ : (ℕ × ℕ) → ℂ → ℂ), 0 < ρ ∧
          (∀ᶠ p in F,
            let B := disk w (ρ * e p)
            Y p 0 ∈ B ∧ UnivalentOn B (γ p) ∧ γ p (Y p 0) = Y p (T p) ∧
            MapsTo (fun z => (r p.2 : ℂ) * γ p z) B
              (lagPiece c Γ (x p.2) (Q p) m (T p)) ∧
            EqOn (pairIterate c r p (T p) ∘ γ p) id B) ∧
          (∀ (q : (ℕ × ℕ) → ℕ) (x' : (ℕ × ℕ) → ℂ) (b : ℝ),
            (∀ p, x' p ∈ E) → 0 < b →
            let Y' (p : ℕ × ℕ) := rescaledLagPoint c (x' p) (r p.2) (q p)
            (fun p => Y' p 0 - w) =o[F] e →
            (∀ᶠ p in F, ∀ j ≤ q p, b * r p.2 ≤ ‖lagPoint c (x' p) (q p) j‖) →
            ∀ᶠ p in F, T p ≤ q p ∧ Y' p 0 ∈ disk w (ρ * e p) ∧
              Y' p (T p) = γ p (Y' p 0)) ∧
          ∀ (C b : ℝ), 0 < b → ∀ᶠ p in F, ∀ (q : ℕ) (x' : ℂ),
            x' ∈ E →
            let Y' := rescaledLagPoint c x' (r p.2) q
            ‖Y' 0 - w‖ ≤ C * s p.1 →
            (∀ j ≤ q, b * r p.2 ≤ ‖lagPoint c x' q j‖) →
            T p ≤ q ∧ Y' 0 ∈ disk w (ρ * e p) ∧ Y' (T p) = γ p (Y' 0)

end Specs.YeChenExp.L235
