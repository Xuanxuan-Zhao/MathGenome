import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.UniformLimits

open Filter SingleVariableAnalysis
open scoped Topology
namespace Specs.FourVolumes.AN01

def boundary_limit_local : Prop :=
  ∀ {E : Set ℝ} (L : Filter E) [L.NeBot] (F : ℕ → E → ℝ) (f : E → ℝ) (b : ℕ → ℝ),
    ∀ S : Set E, S ∈ L →
    RealUniformConverges (fun n (x : S) => F n x) (fun x => f x) →
    (∀ n, Tendsto (F n) L (𝓝 (b n))) →
    ∃ B, Tendsto b atTop (𝓝 B) ∧ Tendsto f L (𝓝 B)

def boundary_limit : Prop :=
  ∀ {E : Set ℝ} (L : Filter E) [L.NeBot] (F : ℕ → E → ℝ) (f : E → ℝ) (b : ℕ → ℝ),
    RealUniformConverges F f →
    (∀ n, Tendsto (F n) L (𝓝 (b n))) →
    ∃ B, Tendsto b atTop (𝓝 B) ∧ Tendsto f L (𝓝 B)

def uniform_limit_continuousAt : Prop :=
  ∀ {E : Set ℝ} (c : E) (F : ℕ → E → ℝ) (f : E → ℝ),
    RealUniformConverges F f → (∀ n, ContinuousAt (F n) c) →
    Tendsto (fun n => F n c) atTop (𝓝 (f c)) ∧ ContinuousAt f c

def continuousAt_isolated : Prop :=
  ∀ {E : Set ℝ} (c : E) (f : E → ℝ), ({c} : Set E) ∈ 𝓝 c → ContinuousAt f c

end Specs.FourVolumes.AN01
