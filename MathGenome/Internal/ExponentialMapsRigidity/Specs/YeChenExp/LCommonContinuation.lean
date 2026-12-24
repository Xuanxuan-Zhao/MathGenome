import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCommonShift

open Filter Function MeasureTheory Set
open scoped Asymptotics Topology

namespace Specs.YeChenExp.LCommonContinuation

open Base CPuzzleDef CWidthDef Geometry LEntries Limits LMarkedBranches LCommonShift Scales

/-- Appendix F.5, continuation through the smaller crossing lag and comparison
of the two widths there. The lag and the disk belong to the same crossing
histories throughout. -/
def commonContinuation_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (T : ℕ × ℕ → ℕ),
        let l := freeFilter U
        let F := jointFilter (freeFilter V) l
        let X (p : ℕ × ℕ) := x p.2
        let Q (p : ℕ × ℕ) := orbitFirstEntryTime c r α p.2 (X p)
        let W p := relativeWidth c Γ (X p) (Q p) m
        let e p := W p (T p)
        (∀ h, (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
          ∀ᶠ n in l, 1 ≤ T (h, n) ∧ T (h, n) ≤ Q (h, n)) →
        Tendsto e F (𝓝 0) →
        ∀ (q : ℕ × ℕ → ℕ) (x' : ℕ × ℕ → ℂ) (b : ℝ),
          (∀ p, x' p ∈ E) → 0 < b →
          let a' p := rescaledLagPoint c (x' p) (r p.2) (q p) 0
          let W' p := relativeWidth c Γ (x' p) (q p) m
          (fun p => a' p - w) =o[F] e →
          (∀ᶠ p in F, ∀ i ≤ q p, b * r p.2 ≤ ‖lagPoint c (x' p) (q p) i‖) →
          ∃ (I₁ D₁ I₂ D₂ : (ℕ × ℕ) → ℕ)
            (γ γ' : (ℕ × ℕ) → ℕ → ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧
            CrossingBranches c Γ r m w F e X Q I₁ D₁ γ ρ ∧
            CrossingBranches c Γ r m w F e x' q I₂ D₂ γ' ρ ∧
            let k p := min (I₁ p) (I₂ p)
            let d p := min (D₁ p) (D₂ p)
            let P p := lagPiece c Γ (X p) (Q p) m (k p)
            let y p := lagPoint c (X p) (Q p) (k p)
            let z p := lagPoint c (x' p) (q p) (k p)
            (∀ᶠ p in F,
              0 < e p ∧ 0 < d p ∧ d p < k p ∧
              e p / 4 ≤ W p (k p) ∧ e p / 4 ≤ W' p (k p) ∧
              min (W p (k p)) (W' p (k p)) ≤ e p / 2 ∧
              (∀ j ≤ k p, EqOn (γ p j) (γ' p j) (disk w (ρ * e p))) ∧
              P p = lagPiece c Γ (x' p) (q p) m (k p)) ∧
            Tendsto (fun p => hyperbolicDistance (P p) (y p) (z p)) F (𝓝 0) ∧
            Tendsto (fun p => conformalRadius (P p) (z p) / conformalRadius (P p) (y p))
              F (𝓝 1) ∧
            Tendsto (fun p => W' p (k p) / W p (k p)) F (𝓝 1)

end Specs.YeChenExp.LCommonContinuation
