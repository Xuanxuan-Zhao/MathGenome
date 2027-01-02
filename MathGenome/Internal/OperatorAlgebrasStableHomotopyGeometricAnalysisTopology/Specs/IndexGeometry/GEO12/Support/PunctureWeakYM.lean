import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureLimit

noncomputable section
open MeasureTheory Filter Set TopologicalSpace P102.U4
open scoped Matrix ENNReal ContDiff Topology
open IndexGeometry.GEO12
open Gauge GaugeSpaces GaugeClosed GaugeBounds YM YM.CurvatureRegularityD0202 YM.Puncture YM.Puncture.Limit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def Specs.IndexGeometry.GEO12.weakTestsLimit : Prop :=
  cutoffCost →
  (∀ {f B : X → ℝ}, Integrable f → Integrable (fun x => B x ^ 2) →
    (∀ χ : X → ℝ, ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball 0 r, χ x = 0) →
      ∃ e : X → ℝ, (∫ x, χ x * f x) = ∫ x, e x ∧
        ∀ᵐ x, ‖e x‖ ≤ B x * ‖gradient χ x‖) → (∫ x, f x) = 0) →
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Data p G)
    {R : ℝ} {A : Form p.M n 1} {F : Form p.M n 2}
    {b : ℕ → Forms n 2} {a : Forms n 2} {r : ℕ → ℝ}
    {h : ℕ → X → Mat n} {g : X → Mat n},
    0 < R → R < p.R → original d R A F →
    Tendsto r atTop (𝓝 0) → (∀ j, 0 < r j ∧ r j < 1) →
    (∀ j, approx G p R (r j) A (b j) (h j)) →
    (∀ j, ∀ᵐ x ∂volume.restrict (shell (r j) 1 : Set X), ∀ i k,
      strength (b j) i k x = (h j x)ᴴ * pullF p R F i k x * h j x) →
    (∃ C : ℝ, ∀ j, ‖b j‖ ≤ C) →
    (∀ i u v, Tendsto (fun j => sobolevUnderlying (b j i u v)) atTop
      (𝓝 (sobolevUnderlying (a i u v)))) →
    WeakCoulomb G (metricField p R) a →
    (∀ᵐ x ∂BoundaryHodge.μ, Tendsto (fun j => h j x) atTop (𝓝 (g x))) →
    (∀ᵐ x ∂BoundaryHodge.μ, ∀ i k, strength a i k x = (g x)ᴴ * pullF p R F i k x * g x) →
    (∀ j, ∀ φ : I → X → Mat n, (∀ i, Test BoundaryHodge.ball G (φ i)) →
      (∀ i, tsupport (φ i) ⊆ (shell (r j) 1 : Set X)) →
      vanishes BoundaryHodge.ball fun x =>
        let m := metricField p R x
        Real.sqrt m.det / 2 * ∑ i, ∑ k, ∑ s, ∑ t,
          m⁻¹ i s * m⁻¹ k t * G.inner (strength (b j) i k x)
            (covTest (b j) (φ t) s x - covTest (b j) (φ s) t x)) →
    WeakYangMills G (metricField p R) a
