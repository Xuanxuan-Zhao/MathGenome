import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureLimit

noncomputable section
open MeasureTheory TopologicalSpace P102.U4
open scoped Matrix
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12
open Gauge GaugeSpaces GaugeClosed YM YM.CurvatureRegularityD0202 YM.Puncture YM.Puncture.Limit
set_option synthInstance.maxSize 4096

def punctureExteriorYM : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Data p G)
    {R : ℝ}, 0 < R → R < p.R →
  ∀ {A : Form p.M n 1} {F : Form p.M n 2}, original d R A F →
  ∀ {r : ℝ}, 0 < r → r < 1 →
  ∀ {b : Forms n 2} {h : X → Mat n}, approx G p R r A b h →
  (∀ᵐ x ∂volume.restrict (shell r 1 : Set X), ∀ i k,
    strength b i k x = (h x)ᴴ * pullF p R F i k x * h x) →
  ∀ φ : I → X → Mat n, (∀ i, Test BoundaryHodge.ball G (φ i)) →
    (∀ i, tsupport (φ i) ⊆ (shell r 1 : Set X)) →
    vanishes BoundaryHodge.ball fun x =>
      Real.sqrt (metricField p R x).det / 2 * ∑ i, ∑ j, ∑ s, ∑ t,
        (metricField p R x)⁻¹ i s * (metricField p R x)⁻¹ j t * G.inner (strength b i j x)
          (covTest b (φ t) s x - covTest b (φ s) t x)
end Specs.IndexGeometry.GEO12
