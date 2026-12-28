import Mathlib.Basic.Real.Sign
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_09

open Filter Topology Set
open VariationalNotes.ConvexAnalysis.Specs
namespace Specs.FourVolumeAnalysis.AN09

def absoluteValueFlowType : Prop :=
  let φ : ℝ → WithTop ℝ := fun x => ↑|x|
  let B := hilbertSubdifferential φ
  let u := fun x t : ℝ => Real.sign x * max (|x| - t) 0
  Proper φ ∧ IsConvex φ ∧ IsLowerSemicontinuous φ ∧
  (∀ x : ℝ, 0 < x → graphValue B x = {1}) ∧
  graphValue B 0 = Icc (-1) 1 ∧
  (∀ x : ℝ, x < 0 → graphValue B x = {-1}) ∧
  (∀ h : ℝ, 0 < h → ∀ z, resolvent B h z = u z h) ∧
  (∀ x : ℝ, ∀ t : ℝ, 0 < t → ∀ n : ℕ, 0 < n →
    (resolvent B (t/n))^[n] x = u x t) ∧
  (∀ x : ℝ, ∀ t ≥ 0,
    Tendsto (fun n : ℕ => (resolvent B (t/n))^[n] x) atTop (𝓝 (u x t))) ∧
  (∀ x : ℝ, ∀ b ≥ 0, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ p n, EulerPartition p n b → eulerMesh p n < δ →
      ∀ t ∈ Icc (0:ℝ) b, ‖eulerStep B x p n t - u x t‖ < ε ∧
        ‖eulerLinear B x p n t - u x t‖ < ε) ∧
  (∀ x : ℝ, ∀ b ≥ 0, StrongSolution B x b (u x)) ∧
  (∀ t, u 0 t = 0) ∧
  (∀ x t : ℝ, |x| ≤ t → u x t = 0) ∧
  (∀ x t : ℝ, t < |x| → HasDerivAt (u x) (-Real.sign x) t) ∧
  (∀ x t : ℝ, |x| < t → HasDerivAt (u x) 0 t) ∧
  (∀ x : ℝ, x ≠ 0 → ¬ DifferentiableAt ℝ (u x) |x|)

end Specs.FourVolumeAnalysis.AN09
