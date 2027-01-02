import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeBounds

noncomputable section
open MeasureTheory IndexGeometry.GEO12
open scoped NNReal ENNReal
namespace IndexGeometry.GEO12.GaugeClosed
open Gauge GaugeSpaces BoundaryHodge GaugeBounds
set_option synthInstance.maxSize 4096
variable {T : Type} [TopologicalSpace T] {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev Forms (r : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := D → Coeff ball p r 1

/-- Critical norm in matrix coordinates, using the finite product norm. -/
def Small (a : Forms r p) (η : ℝ) : Prop :=
  ∃ b : Forms r 2, (∀ i, value (b i) =ᵐ[μ] value (a i)) ∧ ‖b‖ < η

def Admissible (m : Metrics T) (t : T) (G : StructureGroup r) (η : ℝ)
    (A : Forms r p) : Prop :=
  ∃ (g : Coeff ball p r 2) (a : Forms r p),
    GaugeMap G g ∧ Acts A g a ∧ Coulomb m t a ∧ Small a η ∧
    SmoothRep g ∧ ∀ i, SmoothRep (a i)

def CurvatureSmall (A : Forms r p) (ε : ℝ) : Prop :=
  ∀ i j u v, eLpNorm (fun x => strength A i j x u v) 2 μ < ENNReal.ofReal ε
end IndexGeometry.GEO12.GaugeClosed

namespace Specs.IndexGeometry.GEO12.GaugeClosed
open _root_.IndexGeometry.GEO12.GaugeClosed _root_.IndexGeometry.GEO12.Gauge
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.BoundaryHodge
open _root_.IndexGeometry.GEO12.GaugeBounds
set_option synthInstance.maxSize 4096
/-- Uniform thresholds for the closedness step of D02.01. The path may
in particular be the smooth dilation path in fixed scaled coordinates. -/
def closedPath : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    ∀ (r : ℕ) (G : StructureGroup r), ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (t : T) (A : Set.Icc (0 : ℝ) 1 → Forms r p), Continuous A →
      (∀ s, Connection G (A s)) → (∀ s i, SmoothRep (A s i)) →
      (∀ s, CurvatureSmall (A s) ε) →
      IsClosed {s | Admissible m t G η (A s)}
end Specs.IndexGeometry.GEO12.GaugeClosed
