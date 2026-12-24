import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegular
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales

open Set
open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.MRegime (MRegime)
open Specs.YeChenExp.MRegular (regularLocus)
open Specs.YeChenExp.Scales (IsScale effectiveTimes rescaledIterate)

namespace Specs.YeChenExp.M171

/-- Lemma 17.1. A nonconstant limit on a disk of a regular component
extends as a limit on that component and covers a regular component. -/
def rescaledIterate_continuation_cover_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (a : ℂ) (i : ℕ → ℕ) (z : ℂ) (ρ : ℝ) (G : ℂ → ℂ),
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    a ∈ regularLocus U r μ → i ∈ effectiveTimes c U r → 0 < ρ →
    let A := connectedComponentIn (regularLocus U r μ) a
    let D := Metric.ball z ρ
    D ⊆ A →
    (∃ x ∈ D, ∃ y ∈ D, G x ≠ G y) →
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D (rescaledIterate c r i) G →
    ∃ (b : ℂ) (H : ℂ → ℂ),
      b ∈ regularLocus U r μ ∧ EqOn H G D ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) A (rescaledIterate c r i) H ∧
      PlaneHolomorphicCover A (connectedComponentIn (regularLocus U r μ) b) H

end Specs.YeChenExp.M171
