import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegularBoundary
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Cover

open Filter Set
open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.MRegime (MRegime)
open Specs.YeChenExp.MRegular (regularLocus)
open Specs.YeChenExp.MRescale (cutoffTime)
open Specs.YeChenExp.MSingularSet (PositiveRational cutoffSingularSet)
open Specs.YeChenExp.Scales (IsScale effectiveTimes rescaledIterate)

namespace Specs.YeChenExp.MLimitSheets

/-- The first continuation stage in the proof of the field-coordinate covering
lemma. The limit extends to a connected open set covering the complement of the
cutoff singular set and zero. -/
def rescaledIterate_limitCover_type : Prop :=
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
        IsOpen W ∧ IsConnected W ∧ D ⊆ W ∧ EqOn H G D ∧
        PlaneHolomorphicCover W X H ∧
        HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W
          (rescaledIterate c r i) H ∧
        MapsTo H (W ∩ A) (regularLocus U r μ)

end Specs.YeChenExp.MLimitSheets
