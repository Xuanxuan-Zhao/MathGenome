import Mathlib.Analysis.CStarAlgebra.Matrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeBounds

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal ContDiff Matrix.Norms.L2Operator
namespace IndexGeometry.GEO12.GaugeOpen
open BoundaryHodge GaugeBounds
open GaugeSpaces (Coeff value strength GaugeMap Connection Acts)
variable {T : Type} [TopologicalSpace T] {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev Forms (r : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := D → Coeff ball p r 1
abbrev Entries (r : ℕ) := Fin r × Fin r × Bool
abbrev dim (r : ℕ) := Fintype.card (Entries r)

def entry (l : Fin (dim r)) (a : Gauge.Mat r) : ℝ :=
  let e := (Fintype.equivFin (Entries r)).symm l
  if e.2.2 then (a e.1 e.2.1).re else (a e.1 e.2.1).im

/-- Sum of real coordinate W¹² norms in the faithful representation. -/
def Represents (a : Forms r p) (b : Potential (dim r) 2) : Prop :=
  ∀ l i, underlying (b l) i =ᵐ[μ] fun x => entry l (value (a i) x)

/-- Sum of component L² norms using the unitary invariant operator norm. -/
def Small (A : Forms r p) (ε : ℝ) : Prop :=
  ∃ R : D → D → P201Specs.Lp ℝ ball 2,
    (∀ i j, ∀ᵐ x ∂μ, R i j x = ‖strength A i j x‖) ∧ (∑ i, ∑ j, ‖R i j‖) < ε

def Pair (m : Metrics T) (t : T) (G : Gauge.StructureGroup r) (A a : Forms r p) : Prop :=
  (∃ g : Coeff ball p r 2, GaugeMap G g ∧ SmoothRep g ∧ Acts A g a) ∧
  (∀ i, SmoothRep (a i)) ∧ Coulomb m t a

def Admissible (m : Metrics T) (t : T) (G : Gauge.StructureGroup r) (A : Forms r p)
    (η : ℝ) : Prop :=
  ∃ a b, Pair m t G A a ∧ Represents a b ∧ size b < η

def Dilated (A : Set.Icc (0 : ℝ) 1 → Forms r p) : Prop :=
  ∃ f : D → X → Gauge.Mat r,
    (∀ i u v, ContDiffOn ℝ ∞ (fun x => f i x u v) (Metric.closedBall 0 1)) ∧
    ∀ s i, value (A s i) =ᵐ[μ] fun x => (s : ℝ) • f i ((s : ℝ) • x)

end IndexGeometry.GEO12.GaugeOpen

namespace Specs.IndexGeometry.GEO12.GaugeOpen
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.GaugeOpen _root_.IndexGeometry.GEO12.GaugeBounds

/-- Uniform for every sufficiently small η, allowing a common choice with closedness. -/
def margin : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : BoundaryHodge.Metrics T)
    (r : ℕ) (G : Gauge.StructureGroup r), ∃ δ : ℝ, 0 < δ ∧
    ∀ η : ℝ, 0 < η → η ≤ δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (t : T) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    ∀ A a : Forms r p, GaugeSpaces.Connection G A → (∀ i, SmoothRep (A i)) →
      Small A ε → Pair m t G A a → ∀ b, Represents a b → size b < η → size b < η / 2

/-- Applies to any continuous W¹ᵖ path of smooth connections, in particular
the dilation path on the closed parameter interval. -/
def openness : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : BoundaryHodge.Metrics T)
    (r : ℕ) (G : Gauge.StructureGroup r) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))],
    2 < p → p < 4 → ∃ δ : ℝ, 0 < δ ∧
    ∀ η : ℝ, 0 < η → η ≤ δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (t : T) (A : Set.Icc (0 : ℝ) 1 → Forms r p), (Continuous A ∨ Dilated A) →
      (∀ s, GaugeSpaces.Connection G (A s)) → (∀ s i, SmoothRep (A s i)) →
      (∀ s, Small (A s) ε) → IsOpen {s | Admissible m t G (A s) η}
end Specs.IndexGeometry.GEO12.GaugeOpen
