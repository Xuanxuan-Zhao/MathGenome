import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OrthogonalCoordinates
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

noncomputable section
open MeasureTheory JointExpansions.AN19 Filter
open scoped ContDiff Topology
namespace JointExpansions.AN16.RapidMollification
variable {n : ℕ}

def Rapid (f : E n → ℂ) : Prop :=
  Continuous f ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x, (1 + ‖x‖)^k * ‖f x‖ ≤ C

def Kernel (ε : ℝ) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball 0 ε ∧
    (∀ x, 0 ≤ φ x) ∧ (∫ x, φ x) = 1

def mollify (φ : E n → ℝ) (f : E n → ℂ) (x : E n) : ℂ :=
  ∫ y, φ y • f (x - y)

namespace Expected
def planes : Prop :=
  ∀ {n : ℕ} {f : E n → ℂ}, Rapid f → ∀ (v : Direction n) (s : ℝ),
    Integrable (fun z : perp v => f (s • v.val + z.val)) (subspaceVolume (perp v))

def kernels : Prop := ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ φ : E n → ℝ, Kernel ε φ

def schwartz : Prop :=
  ∀ {n : ℕ} {f : E n → ℂ}, Rapid f → ∀ {ε : ℝ} {φ : E n → ℝ}, Kernel ε φ →
    ∃ g : SchwartzMap (E n) ℂ, ⇑g = mollify φ f

def commute : Prop :=
  ∀ {n : ℕ} {f : E n → ℂ}, Rapid f → ∀ {ε : ℝ} {φ : E n → ℝ}, Kernel ε φ →
    ∀ (v : Direction n) (s : ℝ),
      Integrable (fun y => φ y • R f v (s - dot y v.val)) ∧
      R (mollify φ f) v s = ∫ y, φ y • R f v (s - dot y v.val)

def convergence : Prop :=
  ∀ {n : ℕ} {f : E n → ℂ}, Rapid f → ∀ {φ : ℝ → E n → ℝ},
    (∀ ε > 0, Kernel ε (φ ε)) →
    TendstoLocallyUniformly (fun ε => mollify (φ ε) f) f (𝓝[>] 0)
end Expected
end JointExpansions.AN16.RapidMollification
