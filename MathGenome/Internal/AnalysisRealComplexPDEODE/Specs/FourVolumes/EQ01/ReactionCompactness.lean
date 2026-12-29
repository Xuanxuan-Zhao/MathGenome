import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ProjectedDerivative
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialCompact
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace FourVolumes.EQ01.ReactionCompactness.Spec
open PolynomialGalerkin.Spec ProjectedDerivative.Spec Time
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

def Compactness : Prop :=
  ∀ (n : ℕ) (Ω : P201.Domain (n+1)), P201.IsBoundedLipschitzOpen Ω →
  ∀ p : ℕ, 1 ≤ p → ∀ F : Polynomial ℝ, F.natDegree = 2*p-1 → 0 < F.leadingCoeff →
  ∀ e : ℕ → P201.Test ℝ Ω, Orthonormal ℝ (mode e) →
  Dense (Submodule.span ℝ (range (mode e)) : Set (P201.Lp ℝ Ω 2)) →
  ∀ (g : P201.Lp ℝ Ω 2) (T : {t : ℝ // 0 < t}) (c C B : ℝ)
    (a : ∀ m : ℕ, ℝ → Fin m → ℝ), (∀ m, Solution e p F g T.val c C B (a m)) →
  let μ := timeMeasure T
  let ν := P201.domainMeasure Ω
  let ρ := μ.prod ν
  let q := ENNReal.ofReal (dual p)
  let w := fun m (z : ℝ × P201.Space (n+1)) => field e (a m z.1) z.2
  ∃ (s : ℕ → ℕ) (_ : StrictMono s)
    (v : ℕ → Lp (P201.Lp ℝ Ω 2) 2 μ) (u : Lp (P201.Lp ℝ Ω 2) 2 μ)
    (x : ℕ → Lp ℝ 2 ρ) (y : Lp ℝ 2 ρ),
    (∀ m, ⇑(v m) =ᵐ[μ] fun t => synth e (a m t)) ∧
    (∀ m, ⇑(x m) =ᵐ[ρ] w m) ∧
    (∀ᵐ t ∂μ, ⇑(u t) =ᵐ[ν] fun z => y (t,z)) ∧
    Tendsto (v ∘ s) atTop (𝓝 u) ∧ Tendsto (x ∘ s) atTop (𝓝 y) ∧
    ∃ (_ : Fact (1 ≤ q)) (b : ℕ → Lp ℝ q ρ) (d : Lp ℝ q ρ),
      (∀ m, ⇑(b m) =ᵐ[ρ] F.eval ∘ w m) ∧ ⇑d =ᵐ[ρ] F.eval ∘ y ∧
      (∀ L : Lp ℝ q ρ →L[ℝ] ℝ, Tendsto (fun k => L (b (s k))) atTop (𝓝 (L d))) ∧
      ∀ φ : ℝ × P201.Space (n+1) → ℝ, MemLp φ (2 * (p : ℝ≥0∞)) ρ →
        Tendsto (fun k => ∫ z, F.eval (w (s k) z) * φ z ∂ρ) atTop
          (𝓝 (∫ z, F.eval (y z) * φ z ∂ρ))
end FourVolumes.EQ01.ReactionCompactness.Spec
