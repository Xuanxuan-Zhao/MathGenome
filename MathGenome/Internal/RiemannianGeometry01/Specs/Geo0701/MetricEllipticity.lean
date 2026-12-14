import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian
import Mathlib.Analysis.Calculus.MeanValue

/-! Coordinate coefficient bounds for the elliptic equations in C05.04. -/

open Set TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData P202.MetricData
open P201Specs Geo0701.WeakLaplacianSpec
open scoped NNReal ContDiff ENNReal Matrix.Norms.Elementwise

namespace Geo0701.MetricEllipticitySpec

noncomputable section

/-- First-order coefficients obtained by expanding the divergence. -/
def firstOrder {n : ℕ} (A : Dirichlet.MatrixField n) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun j => ∑ i, Elliptic.firstPartial (fun y => A y i j) i x)

universe u

def SmoothStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S),
    ContDiffOn ℝ ∞ (coefficientMatrix g c) (chart c).target

def SymmetricStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S),
    ∀ x ∈ (chart c).target, ∀ i j, coefficientMatrix g c x i j = coefficientMatrix g c x j i

def LocalBoundsStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S),
    LocallyLipschitzOn (chart c).target (coefficientOperator g c) ∧
    ∀ (Ω : Domain n), (Ω : Set (Space n)) ⊆ (chart c).target →
      InteriorH2.LocallyUniformlyElliptic Ω (coefficientOperator g c)

def PairingStatement : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ η : Space n),
    inner ℝ (Dirichlet.matrixOperator A ξ) η = ∑ i, ∑ j, A i j * ξ j * η i

def EnergyPairingStatement : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (A : Dirichlet.MatrixField n) (u v : H ℝ Ω 1),
    (∫ x, inner ℝ (Dirichlet.matrixOperator (A x) (hGradient u x)) (hGradient v x)
      ∂domainMeasure Ω) = ellipticEnergyForm Ω A u v

def QuantitativeBoundsStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S) (Ω : Domain n),
    Convex ℝ (Ω : Set (Space n)) → IsCompact (closure (Ω : Set (Space n))) →
    closure (Ω : Set (Space n)) ⊆ (chart c).target →
    ∃ (B L : ℝ≥0) (lam : ℝ), 0 < lam ∧
      InteriorH2.CoefficientBounds Ω (coefficientOperator g c) B L lam

/-- Compact closure covers in particular every ball with closure in the chart. -/
def CompactClosureStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S) (Ω : Domain n),
    IsCompact (closure (Ω : Set (Space n))) →
    closure (Ω : Set (Space n)) ⊆ (chart c).target →
    (∃ B : ℝ, ∀ x ∈ closure (Ω : Set (Space n)), ‖coefficientOperator g c x‖ ≤ B) ∧
    (∃ lam : ℝ, 0 < lam ∧
      (∀ x ∈ closure (Ω : Set (Space n)), ∀ ξ : Space n,
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, coefficientMatrix g c x i j * ξ j * ξ i) ∧
      Dirichlet.Elliptic Ω (coefficientMatrix g c) lam) ∧
    MemLp (coefficientMatrix g c) ∞ (domainMeasure Ω) ∧
    Dirichlet.Symmetric Ω (coefficientMatrix g c) ∧
    Elliptic.EllipticCoefficients Ω (coefficientMatrix g c)
      (firstOrder (coefficientMatrix g c)) (fun _ => 0)

end
end Geo0701.MetricEllipticitySpec
