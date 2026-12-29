import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace FourVolumes.EQ01.C01_09
open Spatial.Spec Symbols.Spec Filter Topology

abbrev Cov (n : ℕ) := Space n →L[ℝ] ℝ
abbrev Hess (n : ℕ) := Space n →L[ℝ] Cov n
variable {n : ℕ}

/-- Only the second-order part is needed separately. A is contraction with
the principal coefficients. The continuous residual r includes the force
minus all terms of order at most one evaluated on the common C¹ field. -/
def Side (u ψ : Space n → ℝ) (p : Space n) (H : Space n → Hess n)
    (A : Space n → Hess n →L[ℝ] ℝ) (r : Space n → ℝ) : Prop :=
  ContinuousWithinAt H {x | 0 < ψ x} p ∧
  ∀ᶠ x in 𝓝[{x | 0 < ψ x}] p, HasFDerivAt (fderiv ℝ u) (H x) x ∧ A x (H x) = r x

def residual (u : Space n → ℝ) (b : Space n → Space n) (d f : Space n → ℝ)
    (x : Space n) : ℝ := f x - fderiv ℝ u x (b x) - d x * u x

/-- At order two the scalar principal symbol is minus A(dφ ⊗ dφ). -/
def JumpStatement : Prop :=
  ∀ {n : ℕ} (φ u : Space n → ℝ) (p : Space n) (H K : Space n → Hess n)
    (A : Space n → Hess n →L[ℝ] ℝ) (b : Space n → Space n) (d f : Space n → ℝ),
    RegularLevelAt 2 φ p → ContDiffAt ℝ 1 u p →
    (∀ B, ContinuousAt (fun z : Space n × Hess n => A z.1 z.2) (p, B)) →
    ContinuousAt b p → ContinuousAt d p → ContinuousAt f p →
    Side u φ p H A (residual u b d f) → Side u (-φ) p K A (residual u b d f) → H p ≠ K p →
    A p ((fderiv ℝ φ p).smulRight (fderiv ℝ φ p)) = 0

/-- Coordinates are x,t in that order. -/
def phase (c : ℝ) : Cov 2 := EuclideanSpace.proj 0 - c • EuclideanSpace.proj 1
def wave (c : ℝ) (z : Space 2) : ℝ := max (phase c z) 0 ^ 2
def frontHess (c : ℝ) : Hess 2 := ((2 : ℝ) • phase c).smulRight (phase c)
def waveOp (c : ℝ) (H : Hess 2) : ℝ :=
  H (P201Specs.coordinate 2 1) (P201Specs.coordinate 2 1) -
    c^2 * H (P201Specs.coordinate 2 0) (P201Specs.coordinate 2 0)

def WaveStatement : Prop :=
  ∀ c : ℝ, ContDiff ℝ 1 (wave c) ∧
    (∀ z, 0 < phase c z → HasFDerivAt (fderiv ℝ (wave c)) (frontHess c) z) ∧
    (∀ z, phase c z < 0 → HasFDerivAt (fderiv ℝ (wave c)) (0 : Hess 2) z) ∧
    (∀ z, phase c z ≠ 0 → waveOp c (fderiv ℝ (fderiv ℝ (wave c)) z) = 0) ∧
    ∀ p, phase c p = 0 →
      RegularLevelAt 2 (phase c) p ∧ waveOp c ((phase c).smulRight (phase c)) = 0 ∧
      Tendsto (fderiv ℝ (fderiv ℝ (wave c))) (𝓝[{z | 0 < phase c z}] p) (𝓝 (frontHess c)) ∧
      Tendsto (fderiv ℝ (fderiv ℝ (wave c))) (𝓝[{z | phase c z < 0}] p) (𝓝 0) ∧
      frontHess c ≠ 0
end FourVolumes.EQ01.C01_09
