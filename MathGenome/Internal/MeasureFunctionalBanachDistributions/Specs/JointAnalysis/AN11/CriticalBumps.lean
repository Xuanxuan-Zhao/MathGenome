import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.ConcentrationScaling

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4
open P102.Sobolev.EndpointNoncompactness
open scoped ContDiff ENNReal Topology
namespace JointAnalysis.AN11.Expected

/-- AN11-C05-02, interior concentration witnesses for the two endpoints.
The derivative representatives are ambient smooth functions. -/
def CriticalBumps : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)),
    (Ω : Set (Space d)).Nonempty → ∀ (m k : ℕ), k < m →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    ∃ (x₀ : Space d) (φ : Space d → 𝕜) (ε : ℕ → ℝ)
      (f : ℕ → TestSpace 𝕜 Ω) (u : ℕ → Sobolev 𝕜 Ω m p) (α : MultiIndex d),
      x₀ ∈ Ω ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.ball 0 1 ∧ φ ≠ 0 ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n, ⇑(f n) = rescale φ x₀ (m - (d : ℝ) / p.toReal) (ε n)) ∧
      (∀ n, sobolevUnderlying (u n) = testToDomainLp Ω p (f n)) ∧
      (∀ n (γ : SobolevIndex d m), (sobolevDerivative (u n) γ : Space d → 𝕜)
        =ᵐ[volume.restrict (Ω : Set (Space d))] multiPartial (f n) γ.val) ∧
      (∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) ∧ α.card = k ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
        1 / q.toReal = 1 / p.toReal - ((m : ℝ) - k) / d →
        (∃ c : ℝ, 0 < c ∧ ∀ n,
          (eLpNorm (multiPartial (f n) α) q (volume.restrict (Ω : Set (Space d)))).toReal = c) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set (Space d)),
          Tendsto (fun n => multiPartial (f n) α x) atTop (𝓝 0))) ∧
      (∀ β : ℝ, β = m - (d : ℝ) / p.toReal - k → 0 < β → β < 1 →
        (∀ γ : MultiIndex d, γ.card ≤ k →
          TendstoUniformlyOn (fun n => multiPartial (f n) γ) 0 atTop
            (closure (Ω : Set (Space d)))) ∧
        (∀ n, ∃ x ∈ (Ω : Set (Space d)), ∃ y ∈ (Ω : Set (Space d)), x ≠ y ∧
          ‖x - y‖ ^ β ≤ ‖multiPartial (f n) α x - multiPartial (f n) α y‖))

end JointAnalysis.AN11.Expected
