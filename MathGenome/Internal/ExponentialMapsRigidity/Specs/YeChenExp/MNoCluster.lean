import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLimitSheets

open Filter Set
open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.MRegime (MRegime)
open Specs.YeChenExp.MRegular (regularLocus)
open Specs.YeChenExp.MRescale (cutoffTime)
open Specs.YeChenExp.MSingularSet (PositiveRational cutoffSingularSet closedSingularSet)
open Specs.YeChenExp.Scales (IsScale effectiveTimes rescaledIterate)
open scoped Topology

namespace Specs.YeChenExp.MNoCluster

/-- The continuation covering in Appendix F has no cluster value in its base
at a boundary point in the original regular component. The excluded regular
value near zero is chosen in the same base. -/
def rescaledIterate_limitCover_noCluster_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (a : ℂ) (i : ℕ → ℕ) (z : ℂ) (ρ : ℝ) (G : ℂ → ℂ),
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    a ∈ regularLocus U r μ →
    i ∈ effectiveTimes c U r → (∀ᶠ n in freeFilter U, 0 < i n) →
    0 < ρ →
    let A := connectedComponentIn (regularLocus U r μ) a
    let D := Metric.ball z ρ
    D ⊆ A →
    (∃ x ∈ D, ∃ y ∈ D, G x ≠ G y) →
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D (rescaledIterate c r i) G →
    ∃ δ : PositiveRational,
      (∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r (δ.1 : ℝ) n) ∧
      let X := (insert 0 (cutoffSingularSet c U r (δ.1 : ℝ)))ᶜ
      ∃ (W : Set ℂ) (H : ℂ → ℂ) (v : ℂ),
        IsOpen W ∧ IsConnected W ∧ D ⊆ W ∧ EqOn H G D ∧
        PlaneHolomorphicCover W X H ∧
        HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W
          (rescaledIterate c r i) H ∧
        MapsTo H (W ∩ A) (regularLocus U r μ) ∧
        v ∈ closedSingularSet c U r ∧ 0 < ‖v‖ ∧ ‖v‖ < (δ.1 : ℝ) / 2 ∧
        v ∈ X ∧ v ∉ regularLocus U r μ ∧
        ∀ p ∈ frontier W ∩ A, ∀ w ∈ X, ∀ s : ℕ → ℂ,
          (∀ n, s n ∈ W) → Tendsto s atTop (𝓝 p) →
          ¬ Tendsto (H ∘ s) atTop (𝓝 w)

end Specs.YeChenExp.MNoCluster
