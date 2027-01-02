import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeRegular

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace IndexGeometry.GEO12.YamabeTruncatedTesting
open Sobolev Geometry YamabeRegular
local instance (M : Manifold) : MeasurableSpace M := borel M

def Profiles (F : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ L s, ContDiff ℝ ∞ (F L ε s)) ∧
  (∀ L s : ℝ, 0 ≤ s → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ t,
    |F L ε s t| ≤ C * |t| ∧ |deriv (F L ε s) t| ≤ C) ∧
  ∀ L s t : ℝ, 0 < L → 0 ≤ s → 0 ≤ t → ∀ v e : ℕ → ℝ,
    (∀ j, 0 < e j) → Tendsto e atTop (𝓝 0) → Tendsto v atTop (𝓝 t) →
    Tendsto (fun j => (v j - t) / e j) atTop (𝓝 0) →
    Tendsto (fun j => F L (e j) s (v j)) atTop (𝓝 (t * min t L ^ (2*s))) ∧
    Tendsto (fun j => deriv (F L (e j) s) (v j)) atTop
      (𝓝 ((if t < L then 1+2*s else 1) * min t L ^ (2*s)))

def Majorants {M : Manifold} (μ : Measure M) : Prop :=
  ∀ (f : ℕ → M → ℝ) (z : ℝ≥0∞), 1 ≤ z → (∑' j, eLpNorm (f j) z μ) ≠ ⊤ →
    ∃ B : M → ℝ, MemLp B z μ ∧ ∀ᵐ x ∂μ, (∀ j, ‖f j x‖ ≤ B x) ∧
      Tendsto (fun j => f j x) atTop (𝓝 0)

def testedPowersType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (d : PositiveDensity M), d.value = volumeDensity g →
  ∀ (ν : DensityMeasure d), IsFiniteMeasure ν.μ →
  ∀ F, Profiles F → Majorants (M := M) ν.μ →
  ∀ (Y : ℝ) (u : M → ℝ), (∀ᵐ x ∂ν.μ, 0 ≤ u x) → ¬ (u =ᵐ[ν.μ] 0) →
  WeakSolution g ν Y u →
  let p := 2 * M.dim / (M.dim - 2 : ℝ)
  let r := ENNReal.ofReal (p/2)
  let V := fun x => (Y * ‖u x‖ ^ (4 / (M.dim - 2 : ℝ)) - scalar g x) / coefficient M.dim
  MemLp V (ENNReal.ofReal (M.dim / 2 : ℝ)) ν.μ ∧
  ∀ q : ℝ, 2 ≤ q → ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
    let L := (k : ℝ) + 1
    let W := fun x => ‖u x‖ ^ (2 : ℝ) * min ‖u x‖ L ^ (q - 2)
    MemLp W r ν.μ ∧ ∃ D : M → ℝ, (∀ᵐ x ∂ν.μ, 0 ≤ D x) ∧
      let G := fun x => (if u x < L then (q/2)^2 else 1) * D x
      let T := fun x => (if u x < L then q-1 else 1) * D x
      Integrable G ν.μ ∧ Integrable T ν.μ ∧
      eLpNorm W r ν.μ ≤ ENNReal.ofReal (A * ((∫ x, W x ∂ν.μ) + ∫ x, G x ∂ν.μ)) ∧
      (∫ x, T x ∂ν.μ) = ∫ x, V x * W x ∂ν.μ

end IndexGeometry.GEO12.YamabeTruncatedTesting
