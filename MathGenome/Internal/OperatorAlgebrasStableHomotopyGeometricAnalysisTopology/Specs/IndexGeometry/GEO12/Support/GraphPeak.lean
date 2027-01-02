import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.GraphPeak
open Geometry TensorCalculus
variable {N : Manifold} (h : RiemannianMetric N)

structure Sheet where
  S : Manifold
  dim : S.dim = 2
  closed : Closed S
  g : RiemannianMetric S
  f : S → N
  embedded : Embedding S N f
  induced : Isometric h g f
  minimal : ∀ p : S, ∑ i, ∑ j, (gram g p (basis p))⁻¹ i j •
    secondForm h g f (coordField p i) (coordField p j) p = 0

variable {h} (s : Sheet h)

def II (p : s.S) (v w : Tangent s.S p) :=
  secondForm h s.g s.f (extend p v) (extend p w) p

def A (p : s.S) : ℝ :=
  Real.sqrt (traceMetric s.g p fun u v => traceMetric s.g p fun w z =>
    h.g (s.f p) (II s p u w) (II s p v z))

local instance meas (M : Manifold) : MeasurableSpace M := borel M

def area (P : ChartPartition s.S) : Measure s.S :=
  Measure.sum fun i : P.indices =>
    let a := P.center i
    let e := extChartAt s.S.model a
    Measure.map e.symm ((volume.restrict (e '' P.piece i)).withDensity fun z =>
      let q := e.symm z
      ENNReal.ofReal (Real.sqrt (Matrix.of (fun j k =>
        s.g.g q (chartFrame a q j) (chartFrame a q k))).det))

def portion (x : N) (r : ℝ) : Set s.S :=
  {p | distance h x (s.f p) < ENNReal.ofReal r}

def energy (P : ChartPartition s.S) (x : N) (r : ℝ) :=
  ∫⁻ p in portion s x r, ENNReal.ofReal (A s p ^ 2) ∂area s P

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := Plane × ℝ

def scaledMetric (h : RiemannianMetric N) (L : ℝ) (e : Space → N)
    (v w z : Space) :=
  let D := mfderiv 𝓘(ℝ, Space) N.model e z
  L^2 * h.g (e z) (D v) (D w)

/-- Tangent-plane graph in orthonormal exponential coordinates for L²h. -/
def Graph (p : s.S) (L R δ b : ℝ) (C : ℕ → ℝ) : Prop :=
  ∃ (T : Space ≃ₗ[ℝ] Tangent N (s.f p)) (e : OpenPartialHomeomorph Space N)
    (u : Plane → ℝ) (q : Plane → s.S),
    (∀ v w, h.g (s.f p) (T v) (T w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2) ∧
    (∀ v : Plane, ∃ w, mfderiv s.S.model N.model s.f p w = T (v,0)) ∧
    ball 0 (2*δ) ⊆ e.source ∧
    (∀ z ∈ ball 0 (2*δ), expGraph h (s.f p) (L⁻¹ • T z) (e z)) ∧
    ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (ball 0 (2*δ)) ∧
    (∀ v w, ∀ k : ℕ, ∀ z ∈ ball 0 (2*δ),
      ‖iteratedFDeriv ℝ k (scaledMetric h L e v w) z‖ ≤ C k * ‖v‖ * ‖w‖) ∧
    ContDiffOn ℝ ∞ u (ball 0 δ) ∧ u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
    ContMDiffOn 𝓘(ℝ, Plane) s.S.model ∞ q (ball 0 δ) ∧ q 0 = p ∧
    Set.InjOn q (ball 0 δ) ∧ IsOpen (q '' ball 0 δ) ∧
    (∀ z ∈ ball 0 δ, (z,u z) ∈ ball (0 : Space) (2*δ) ∧
      s.f (q z) = e (z,u z) ∧ q z ∈ portion s (s.f p) (R/L) ∧
      ‖fderiv ℝ u z‖ ≤ 1/10 ∧ (∀ k : ℕ, ‖iteratedFDeriv ℝ k u z‖ ≤ C k) ∧
      A s p - L/2 ≤ A s (q z)) ∧
    ∀ P, ENNReal.ofReal (b / L^2) ≤ area s P (q '' ball 0 δ)

def graphs : Prop :=
  ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N)
    (R K : ℝ), 0 < R → 0 < K →
    ∃ (δ b : ℝ) (C : ℕ → ℝ), 0 < δ ∧ 0 < b ∧
      ∀ (s : Sheet h) (p : s.S) (L : ℝ), 1 ≤ L →
      (∀ z ∈ portion s (s.f p) (R/L), A s z ≤ K*L) → Graph s p L R δ b C

def peak : Prop :=
  ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ h : RiemannianMetric N,
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Sheet h) (P : ChartPartition s.S) (x : N) (r : ℝ),
      0 < r → r ≤ 1 → (∃ p ∈ portion s x r,
        2 ≤ (r - (distance h x (s.f p)).toReal) * A s p) →
      ENNReal.ofReal ε ≤ energy s P x r

end IndexGeometry.GEO12.GraphPeak
