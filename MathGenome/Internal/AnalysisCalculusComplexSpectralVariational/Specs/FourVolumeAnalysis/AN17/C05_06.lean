import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_05
import Mathlib.Topology.UnitInterval

noncomputable section
namespace FourVolumeAnalysis.AN17

universe u

def passEndpoints : Set unitInterval := {0, 1}

/-- Restriction of the straight path to the two endpoints. -/
def passBoundary {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X) : C(↥passEndpoints, X) :=
  ⟨fun t => (t.val.val : ℝ) • e,
    (continuous_subtype_val.comp continuous_subtype_val).smul continuous_const⟩

def mountainPassLevel {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → ℝ) (e : X) : ℝ :=
  minimaxLevel J passEndpoints (passBoundary e)

def MinimaxSpec.mountainPass : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {J : X → ℝ} (hJ : ContDiff ℝ 1 J) {r α : ℝ} {e : X},
    0 < r → J 0 = 0 → 0 < α → (∀ u : X, ‖u‖ = r → α ≤ J u) →
    r < ‖e‖ → J e < α →
    α ≤ mountainPassLevel J e ∧
    (PalaisSmaleAt J hJ (mountainPassLevel J e) → IsCriticalValue J hJ (mountainPassLevel J e))

end FourVolumeAnalysis.AN17
