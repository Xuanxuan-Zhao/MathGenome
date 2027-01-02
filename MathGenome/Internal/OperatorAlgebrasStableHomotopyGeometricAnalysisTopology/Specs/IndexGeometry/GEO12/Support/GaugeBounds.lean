import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryHodge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeSpaces

noncomputable section
open MeasureTheory P102.U4
open scoped NNReal ENNReal ContDiff
namespace IndexGeometry.GEO12.GaugeBounds
open BoundaryHodge
variable {T : Type} [TopologicalSpace T] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev Potential (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := Fin n → Form 1 p
abbrev Curl (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := Fin n → D → D → Scalar 0 p
abbrev Tensor (n : ℕ) (p : ℝ≥0∞) := Fin n → D → D → P201Specs.Lp ℝ ball p
abbrev Bracket (n : ℕ) := Fin n → Fin n → Fin n → ℝ

def size (a : Potential n p) := ∑ l, ∑ i, ‖a l i‖
def curvatureSize (F : Tensor n p) := ∑ l, ∑ i, ∑ j, ‖F l i j‖

/-- In real Lie algebra coordinates with structure constants c, d is the
distributional exterior derivative of a and F is its curvature in this gauge.
The estimate works for any bilinear bracket. -/
def System (m : Metrics T) (t : T) (c : Bracket n) (a : Potential n p)
    (d : Curl n p) (F : Tensor n p) : Prop :=
  (∀ l, Absolute m t (underlying (a l)) (d l, 0)) ∧
  ∀ l i j, ∀ᵐ x ∂μ, F l i j x = sobolevUnderlying (d l i j) x +
    ∑ u, ∑ v, c l u v * (underlying (a u) i x * underlying (a v) j x)

def Bound (m : Metrics T) (c : Bracket n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (η C : ℝ) : Prop :=
  ∀ t (a : Potential n p) d F, System m t c a d F →
    ∀ b : Potential n 2, (∀ l i, underlying (b l) i =ᵐ[μ] underlying (a l) i) →
    size b < η → size a ≤ 2 * C * curvatureSize F

open Gauge GaugeSpaces in
def SmoothRep {r k : ℕ} (u : Coeff ball p r k) : Prop :=
  ∃ f : BoundaryHodge.X → Mat r, value u =ᵐ[μ] f ∧
    ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) (Metric.closedBall 0 1)

/-- Test the metric adjoint on all smooth scalar functions, componentwise,
including tests nonzero on the boundary. -/
def Coulomb {r : ℕ} (m : Metrics T) (t : T) (a : D → GaugeSpaces.Coeff ball p r 1) : Prop :=
  ∀ u v : Fin r, ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
    (∫ x, (m.density t x : ℂ) * (∑ i, ∑ j, (m.inv t x i j : ℂ) *
      GaugeSpaces.value (a j) x u v * (partialAt φ i x : ℂ)) ∂μ) = 0
end IndexGeometry.GEO12.GaugeBounds

namespace Specs.IndexGeometry.GEO12.GaugeBounds
open _root_.IndexGeometry.GEO12.GaugeBounds _root_.IndexGeometry.GEO12.BoundaryHodge
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.GaugeSpaces

def estimates : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T) (n : ℕ) (c : Bracket n),
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
      ∃ η Cp : ℝ, 0 < η ∧ 0 < Cp ∧ Bound m c 2 η C ∧ Bound m c p η Cp

def bootstrap : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T) (t : T)
    (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    ∀ (r : ℕ) (G : StructureGroup r) (A a : D → Coeff ball p r 1) (g : Coeff ball p r 2),
      Connection G A → (∀ i, SmoothRep (A i)) → GaugeMap G g → Acts A g a →
      Coulomb m t a → SmoothRep g ∧ ∀ i, SmoothRep (a i)
end Specs.IndexGeometry.GEO12.GaugeBounds
