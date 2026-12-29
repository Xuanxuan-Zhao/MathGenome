import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTConfinement
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace A056.OT

def WeakGradientL2Loc {d : ℕ} (g : E d → ℝ) (G : E d → E d) : Prop :=
  (∀ s, IsCompact s → MemLp g 2 (volume.restrict s) ∧ MemLp G 2 (volume.restrict s)) ∧
  ∀ (v : E d) (φ : E d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x * ⟪G x, v⟫) = ∫ x, (-fderiv ℝ φ x v) * g x

def Spec.weightedDensity : Prop :=
  ∀ {d : ℕ} {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, Continuous V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∀ (h₀ : 0 < gibbsMass V) (hfin : gibbsMass V < ⊤),
    let γ := (gibbsLaw V h₀ hfin : Measure (E d))
    ∀ (g : E d → ℝ) (G : E d → E d), WeakGradientL2Loc g G →
    MemLp g 2 γ → MemLp G 2 γ →
    ∃ u : ℕ → E d → ℝ, (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) ∧
      Tendsto (fun n => eLpNorm (u n - g) 2 γ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (gradient (u n) - G) 2 γ) atTop (𝓝 0)

end A056.OT
