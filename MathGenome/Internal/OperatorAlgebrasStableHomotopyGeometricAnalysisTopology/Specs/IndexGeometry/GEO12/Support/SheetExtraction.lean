import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphIdentities
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
open Metric Filter
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak
variable {N : Manifold} (h : RiemannianMetric N)

/-- The trace of the ambient Hessian of a regular defining function on the
graph tangent space vanishes. The frame is the pushforward of the graph frame. -/
def MinimalGraph (e : OpenPartialHomeomorph Space N) (u : Plane → ℝ) (z : Plane) : Prop :=
  let y := e (z,u z)
  let V := fun i : Fin 2 => mfderiv 𝓘(ℝ, Space) N.model
    e (z,u z) (EuclideanSpace.single i 1, fderiv ℝ u z (EuclideanSpace.single i 1))
  let G := Matrix.of fun i j => h.g y (V i) (V j)
  let φ := fun x => (e.symm x).2 - u (e.symm x).1
  ∑ i, ∑ j, G⁻¹ i j * GraphIdentities.Hess h φ y (V i) (V j) = 0

def cylinder (r a : ℝ) := ball (0 : Plane) r ×ˢ Set.Ioo (-a) a

def SmoothLimit (r : ℝ) (v : ℕ → Plane → ℝ) (u : Plane → ℝ) : Prop :=
  ∀ k : ℕ, ∀ K : Set Plane, IsCompact K → K ⊆ ball 0 r →
    TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (v n)) (iteratedFDeriv ℝ k u) atTop K

variable {h}
def LocalSheets (s : ℕ → Sheet h) (U : Set N) (x : N) : Prop :=
  ∃ (e : OpenPartialHomeomorph Space N) (r a : ℝ) (m : ℕ)
    (v : Fin m → ℕ → Plane → ℝ) (u : Fin m → Plane → ℝ),
    0 < r ∧ 0 < a ∧ cylinder r a ⊆ e.source ∧ e '' cylinder r a ⊆ U ∧
    x ∈ e '' cylinder r a ∧
    ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (cylinder r a) ∧
    ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' cylinder r a) ∧
    (∀ᶠ n in atTop,
      (∀ i, ContDiffOn ℝ ∞ (v i n) (ball 0 r)) ∧
      ∀ z ∈ ball (0 : Plane) r, StrictMono (fun i => v i n z) ∧
        (∀ i, v i n z ∈ Set.Ioo (-a) a) ∧
        ∀ t ∈ Set.Ioo (-a) a, e (z,t) ∈ Set.range (s n).f ↔ ∃ i, v i n z = t) ∧
    (∀ i, SmoothLimit r (v i) (u i) ∧ ContDiffOn ℝ ∞ (u i) (ball 0 r) ∧
      ∀ z ∈ ball 0 r, u i z ∈ Set.Ioo (-a) a ∧ MinimalGraph h e (u i) z) ∧
    ∀ i j, i < j → Set.EqOn (u i) (u j) (ball 0 r) ∨ ∀ z ∈ ball 0 r, u i z < u j z

def BoundedArea (s : ℕ → Sheet h) : Prop :=
  ∃ B : ℝ, ∀ n, ∃ P, area (s n) P Set.univ ≤ ENNReal.ofReal B

def LocalBounds (s : ℕ → Sheet h) (U : Set N) : Prop :=
  ∀ x ∈ U, ∃ r K : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ p ∈ portion (s n) x r, A (s n) p ≤ K

def extraction : Prop :=
  ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N)
    (s : ℕ → Sheet h) (U : Set N), IsOpen U → BoundedArea s → LocalBounds s U →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ x ∈ U, LocalSheets (s ∘ σ) U x

end IndexGeometry.GEO12.SheetExtraction
