import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeSpaces

open MeasureTheory TopologicalSpace
open scoped ENNReal Topology Matrix.Norms.Operator
namespace Specs.IndexGeometry.GEO12.GaugeLogModel
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.GaugeSpaces
set_option synthInstance.maxSize 4096

def logSpace : Prop :=
  ∀ {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r n : ℕ} (G : StructureGroup r)
    (D : Fin n → Fin n → Set (Overlap Ω p G)),
    ∃ S : Submodule ℝ (Fin n → Coeff Ω p r 2), IsClosed (S : Set (Fin n → Coeff Ω p r 2)) ∧
      ∀ f, f ∈ S ↔
        (∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set X), value (f i) x ∈ G.lie) ∧
        ∀ i j, ∀ d ∈ D i j, d.intertwines (f i) (f j)

def groupSpace : Prop :=
  ∀ {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r n : ℕ} (G : StructureGroup r)
    (D : Fin n → Fin n → Set (Overlap Ω p G)),
    ∃ S : Set (Fin n → Coeff Ω p r 2), IsClosed S ∧
      ∀ f, f ∈ S ↔ (∀ i, GaugeMap G (f i)) ∧
        ∀ i j, ∀ d ∈ D i j, d.intertwines (f i) (f j)

open NormedSpace in
def expIntertwines : Prop :=
  ∀ {r : ℕ} (a b t : Mat r), a * t = t * b → exp a * t = t * exp b

open NormedSpace in
def expCriterion : Prop :=
  ∀ {r : ℕ} (G : StructureGroup r), ∃ U ∈ 𝓝 (0 : Mat r),
    ∀ t ∈ G.carrier, ∀ a ∈ U, ∀ b ∈ U, exp a * t = t * exp b ↔ a * t = t * b

end Specs.IndexGeometry.GEO12.GaugeLogModel
