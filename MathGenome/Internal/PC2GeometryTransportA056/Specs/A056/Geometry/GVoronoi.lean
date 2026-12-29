import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMinima

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056.Geometry

/- GEO-04, C05.05. The formulas are total. The geometric results use
full lattices in positive dimension and radii r ≥ 0. -/

def voronoiCell : ∀ {n : ℕ}, Submodule ℤ (E n) → Set (E n) :=
  fun {_} L => {x | ∀ v ∈ L, ‖x‖ ≤ ‖x - v‖}

def coveringRadius : ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ :=
  fun {_} L => sSup ((fun x => ‖x‖) '' voronoiCell L)

def ballPacking : ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → Prop :=
  fun {_} L r => Pairwise fun v w : L =>
    Disjoint (interior (Metric.closedBall v.val r)) (interior (Metric.closedBall w.val r))

def ballCovering : ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → Prop :=
  fun {_} L r => (⋃ v : L, Metric.closedBall v.val r) = Set.univ

def ballMultiplicity : ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → E n → ℝ≥0∞ :=
  fun {_} L r x => ∑' v : L,
    (Metric.closedBall v.val r).indicator (fun _ => (1 : ℝ≥0∞)) x

def spatialMean : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → ℝ → ℝ≥0∞ :=
  fun {n} B r =>
    (∫⁻ x in GLattice.cell B, ballMultiplicity (GLattice.lattice B) r x ∂euclideanVolume n) /
      GLattice.covolume B

def isTriangular : Submodule ℤ (E 2) → ℝ → Prop :=
  fun L a => 0 < a ∧ ∃ B : E 2 ≃ₗ[ℝ] E 2, L = GLattice.lattice B ∧
    (∀ i, ‖GLattice.columns B i‖ = a) ∧
    inner ℝ (GLattice.columns B 0) (GLattice.columns B 1) = a ^ 2 / 2

namespace GVoronoiSpec

def voronoiCellType := ∀ {n : ℕ}, Submodule ℤ (E n) → Set (E n)
def voronoiCellValue : voronoiCellType :=
  fun {_} L => {x | ∀ v ∈ L, ‖x‖ ≤ ‖x - v‖}

def coveringRadiusType := ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ
def coveringRadiusValue : coveringRadiusType :=
  fun {_} L => sSup ((fun x => ‖x‖) '' voronoiCell L)

def ballPackingType := ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → Prop
def ballPackingValue : ballPackingType :=
  fun {_} L r => Pairwise fun v w : L =>
    Disjoint (interior (Metric.closedBall v.val r)) (interior (Metric.closedBall w.val r))

def ballCoveringType := ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → Prop
def ballCoveringValue : ballCoveringType :=
  fun {_} L r => (⋃ v : L, Metric.closedBall v.val r) = Set.univ

def ballMultiplicityType := ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → E n → ℝ≥0∞
def ballMultiplicityValue : ballMultiplicityType :=
  fun {_} L r x => ∑' v : L,
    (Metric.closedBall v.val r).indicator (fun _ => (1 : ℝ≥0∞)) x

def spatialMeanType := ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → ℝ → ℝ≥0∞
def spatialMeanValue : spatialMeanType :=
  fun {n} B r =>
    (∫⁻ x in GLattice.cell B, ballMultiplicity (GLattice.lattice B) r x ∂euclideanVolume n) /
      GLattice.covolume B

def isTriangularType := Submodule ℤ (E 2) → ℝ → Prop
def isTriangularValue : isTriangularType :=
  fun L a => 0 < a ∧ ∃ B : E 2 ≃ₗ[ℝ] E 2, L = GLattice.lattice B ∧
    (∀ i, ‖GLattice.columns B i‖ = a) ∧
    inner ℝ (GLattice.columns B 0) (GLattice.columns B 1) = a ^ 2 / 2

end GVoronoiSpec
end A056.Geometry
