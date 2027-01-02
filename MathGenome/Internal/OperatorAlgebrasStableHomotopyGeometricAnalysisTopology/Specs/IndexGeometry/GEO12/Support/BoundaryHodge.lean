import MathGenome.Internal.LinearPDE.P201Specs.Common.SpatialInterfaces

noncomputable section
open MeasureTheory Set P201Specs
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.BoundaryHodge

abbrev X := Space 4
abbrev D := Fin 4
def ball : Domain 4 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
abbrev μ := domainMeasure ball

/-- The inverse metric in scaled coordinates, with all spatial jets continuous
in the compact parameter up to the boundary. -/
structure Metrics (I : Type) [TopologicalSpace I] where
  inv : I → X → Matrix D D ℝ
  positive : ∀ t, ∀ x ∈ Metric.closedBall (0 : X) 1, (inv t x).PosDef
  smooth : ∀ t i j, ContDiffOn ℝ ∞ (fun x => inv t x i j) (Metric.closedBall 0 1)
  jets : ∀ m : ℕ, ∀ i j, ContinuousOn
    (fun z : I × X => iteratedFDerivWithin ℝ m (fun x => inv z.1 x i j)
      (Metric.closedBall 0 1) z.2) (univ ×ˢ Metric.closedBall 0 1)

variable {I : Type} [TopologicalSpace I]
def Metrics.density (g : Metrics I) (t : I) (x : X) :=
  (Real.sqrt (g.inv t x).det)⁻¹

abbrev Scalar (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := W ℝ ball k p
abbrev Field (p : ℝ≥0∞) := D → P201Specs.Lp ℝ ball p
abbrev Form (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := D → Scalar k p
abbrev Data (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  (D → D → Scalar k p) × Scalar k p

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def underlying (u : Form k p) : Field p := fun i => P102.U4.sobolevUnderlying (u i)

def partialAt (φ : X → ℝ) (i : D) (x : X) := fderiv ℝ φ x (coordinate 4 i)

/-- f = (da, d* a). Testing the adjoint identity on unrestricted smooth
functions encodes the vanishing weak normal trace. -/
def Absolute (g : Metrics I) (t : I) (a : Field p) (f : Data k p) : Prop :=
  (∀ i j : D, ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ (ball : Set X) →
    (∫ x, P102.U4.sobolevUnderlying (f.1 i j) x * φ x ∂μ) =
      ∫ x, (a i x * partialAt φ j x - a j x * partialAt φ i x) ∂μ) ∧
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
    (∫ x, g.density t x * P102.U4.sobolevUnderlying f.2 x * φ x ∂μ) =
      ∫ x, g.density t x * (∑ i, ∑ j, g.inv t x i j * a j x * partialAt φ i x) ∂μ

/-- Express the Lie algebra in an orthonormal real basis. Use sums of
coordinate Sobolev norms on the unit ball after rescaling. -/
def Estimate (g : Metrics I) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (t : I) (r : ℕ) (a : Fin r → Field p) (f : Fin r → Data k p),
    (∀ l, Absolute g t (a l) (f l)) →
    ∃ u : Fin r → Form (k+1) p, (∀ l, underlying (u l) = a l) ∧
      (∑ l, ∑ i, ‖u l i‖) ≤ C * ((∑ l, ∑ i, ∑ j, ‖(f l).1 i j‖) + ∑ l, ‖(f l).2‖)

end IndexGeometry.GEO12.BoundaryHodge

namespace Specs.IndexGeometry.GEO12.BoundaryHodge
open _root_.IndexGeometry.GEO12.BoundaryHodge

def regularity : Prop :=
  ∀ (I : Type) [TopologicalSpace I] [CompactSpace I] (g : Metrics I)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ → Estimate g k p

end Specs.IndexGeometry.GEO12.BoundaryHodge
