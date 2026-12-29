import MathGenome.Internal.LinearPDE.P201Specs.Heat.GaussianSemigroup

/-! R057-P2-01-067. Complex recovery for the Euclidean heat kernel. -/
open MeasureTheory Filter P201Specs P201Specs.Heat
open scoped Topology

namespace NotesR057.P201.U067.Spec

def localRecovery : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ g : Space n → ℂ,
    Continuous g → (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) →
    (∀ t > 0, ∀ x,
      Integrable (fun y => gaussianKernel n t (x - y) • g y) (spatialMeasure n) ∧
      (heatConvolution t g x).re = heatConvolution t (fun y => (g y).re) x ∧
      (heatConvolution t g x).im = heatConvolution t (fun y => (g y).im) x) ∧
    ∀ K : Set (Space n), IsCompact K →
      TendstoUniformlyOn (fun t => heatConvolution t g) g (𝓝[>] 0) K

def globalRecovery : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ g : Space n → ℂ,
    UniformContinuous g → (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) →
    (∀ t > 0, ∀ x, Integrable
      (fun y => gaussianKernel n t (x - y) • g y) (spatialMeasure n)) ∧
    TendstoUniformly (fun t => heatConvolution t g) g (𝓝[>] 0)

def flowZero : Prop := ∀ (n : ℕ) (g : Space n → ℂ), heatFlow 0 g = g

def quadraticPhase : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    let g := fun x : Space n => Complex.exp ((↑(‖x‖ ^ 2 : ℝ) : ℂ) * Complex.I)
    Continuous g ∧ (∀ x, ‖g x‖ = 1) ∧ ¬ UniformContinuous g ∧
      ∀ K : Set (Space n), IsCompact K →
        TendstoUniformlyOn (fun t => heatConvolution t g) g (𝓝[>] 0) K

end NotesR057.P201.U067.Spec
