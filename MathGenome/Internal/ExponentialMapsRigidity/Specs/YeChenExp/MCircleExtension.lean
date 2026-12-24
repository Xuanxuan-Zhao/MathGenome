import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoCluster

open Filter Set
open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.MRegime (MRegime)
open Specs.YeChenExp.MRegular (regularLocus)
open Specs.YeChenExp.MRescale (cutoffTime)
open Specs.YeChenExp.MSingularSet (PositiveRational cutoffSingularSet)
open Specs.YeChenExp.Scales (IsScale effectiveTimes rescaledIterate)
open scoped Topology

namespace Specs.YeChenExp.MCircleExtension

/-- The continuation covering contains the full original regular component.
This is the boundary-extension stage of the field-coordinate covering lemma. -/
def rescaledIterate_limitCover_contains_component_type : Prop :=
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
      ∃ (W : Set ℂ) (H : ℂ → ℂ),
        IsOpen W ∧ IsConnected W ∧ A ⊆ W ∧ EqOn H G D ∧
        PlaneHolomorphicCover W X H ∧
        HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W
          (rescaledIterate c r i) H ∧
        MapsTo H A (regularLocus U r μ)

end Specs.YeChenExp.MCircleExtension
