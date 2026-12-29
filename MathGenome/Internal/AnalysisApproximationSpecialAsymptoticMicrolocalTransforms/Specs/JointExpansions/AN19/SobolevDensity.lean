import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SchwartzRestriction

open Filter TopologicalSpace
open scoped Topology
open P102.U4 (WholeTests cutoffSchwartz)
namespace JointExpansions.AN19.SobolevDensity.Expected

def inclusion : Prop := ∀ (n : ℕ) (s : ℝ) (φ : SchwartzTests n),
  ∃ u : Tempered n, (∀ ψ : SchwartzTests n, u ψ = testPairing φ ψ) ∧
    isSobolevRepresentative s u (fourierSchwartz n φ)

def density : Prop := ∀ (n : ℕ) (s : ℝ) (u : SobolevSpace n s) (ε : ℝ), 0 < ε →
  (∃ φ : SchwartzTests n, HasCompactSupport (sobolevWeight s (fourierSchwartz n φ)) ∧
    sobolevFourierNorm s (sobolevRepresentative u - ⇑(fourierSchwartz n φ)) < ε) ∧
  (∃ φ : SchwartzTests n, HasCompactSupport ⇑φ ∧
    sobolevFourierNorm s (sobolevRepresentative u - ⇑(fourierSchwartz n φ)) < ε)

def truncation : Prop := ∀ n : ℕ, ∃ χ : WholeTests n ℂ,
  (∃ U : Opens (E n), Metric.closedBall (0 : E n) 1 ⊆ (U : Set (E n)) ∧ ∀ x ∈ U, χ x = 1) ∧
  ∀ φ : SchwartzTests n,
    (∀ R x, cutoffSchwartz χ φ R x = χ (R⁻¹ • x) * φ x) ∧
    (∀ R : ℝ, R ≠ 0 → HasCompactSupport ⇑(cutoffSchwartz χ φ R)) ∧
    (∀ k m : ℕ, Tendsto (fun R => SchwartzMap.seminorm ℂ k m (cutoffSchwartz χ φ R - φ))
      atTop (𝓝 0)) ∧
    ∀ s : ℝ, Tendsto (fun R => sobolevFourierNorm s
      (fourierSchwartz n (cutoffSchwartz χ φ R - φ))) atTop (𝓝 0)

end JointExpansions.AN19.SobolevDensity.Expected
