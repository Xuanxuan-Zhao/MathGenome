import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.ConcentrationScaling

/-! R057-P1-02-136, extended sizes for scalar concentration. -/
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev.EndpointNoncompactness
open scoped ENNReal

namespace NotesR057.P102.U136.Expected

def scaling : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (φ : Space d → 𝕜), Continuous φ →
    ∀ (x₀ : Space d) (a r : ℝ), 0 < r → ∀ q : ℝ≥0∞,
      eLpNorm (rescale φ x₀ a r) q volume =
        ENNReal.ofReal (r ^ (a + (d : ℝ) / q.toReal)) * eLpNorm φ q volume

def endpoints : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (φ : Space d → 𝕜), Continuous φ →
    ∀ (x₀ : Space d) (a r : ℝ), 0 < r →
      eLpNorm φ 0 volume = 0 ∧ eLpNorm (rescale φ x₀ a r) 0 volume = 0 ∧
      eLpNorm (rescale φ x₀ a r) ∞ volume =
        ENNReal.ofReal (r ^ a) * eLpNorm φ ∞ volume

def infinite_iff : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (φ : Space d → 𝕜), Continuous φ →
    ∀ (x₀ : Space d) (a r : ℝ), 0 < r → ∀ q : ℝ≥0∞,
      eLpNorm (rescale φ x₀ a r) q volume = ∞ ↔ eLpNorm φ q volume = ∞

def constant_one : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (𝕜 : Type) [RCLike 𝕜] (x₀ : Space d) (a r : ℝ),
    0 < r → ∀ q : ℝ≥0∞, 0 < q → q < ∞ →
      let φ : Space d → 𝕜 := fun _ => 1
      eLpNorm φ q volume = ∞ ∧ eLpNorm (rescale φ x₀ a r) q volume = ∞ ∧
      (eLpNorm (rescale φ x₀ a r) q volume).toReal = 0 ∧
      r ^ (a + (d : ℝ) / q.toReal) * (eLpNorm φ q volume).toReal = 0

def restricted : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)) (φ : Space d → 𝕜),
    Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 1 →
    ∀ (x₀ : Space d) (ρ a r : ℝ), Metric.ball x₀ ρ ⊆ Ω → 0 < r → r < ρ →
    ∀ q : ℝ≥0∞,
      MemLp φ q volume ∧
      MemLp (rescale φ x₀ a r) q (volume.restrict (Ω : Set (Space d))) ∧
      eLpNorm (rescale φ x₀ a r) q (volume.restrict (Ω : Set (Space d))) =
        ENNReal.ofReal (r ^ (a + (d : ℝ) / q.toReal)) * eLpNorm φ q volume

def compatibility : Prop :=
  ScalingExpected.ScalarScaling ∧ ScalingExpected.DerivativeScaling ∧
    ScalingExpected.FamilyScalarScaling

end NotesR057.P102.U136.Expected
