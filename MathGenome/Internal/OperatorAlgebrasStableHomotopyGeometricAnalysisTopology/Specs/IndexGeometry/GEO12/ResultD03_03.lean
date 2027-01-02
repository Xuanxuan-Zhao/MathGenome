import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NoNeck

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleTree
open HarmonicDisk Geometry BubbleBase BubbleScale
open MapEnergy (energyIntegral)
attribute [local instance] baseMeas
variable {M N : Manifold} (h : RiemannianMetric N)

def Neck (u : ℕ → Plane → N) (x : Plane) (c : ℕ → Plane) (r : ℕ → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ s L : ℝ, 0 < s ∧ 1 < L ∧ ∀ᶠ j in atTop,
    let U := closedBall x s \ ball (c j) (L * r j)
    mass h (u j) U ≤ ENNReal.ofReal q ∧
    ∀ y ∈ U, ∀ z ∈ U, distance h (u j y) (u j z) ≤ ENNReal.ofReal q

def total (A : Multiset (Plane → N)) := (A.map (fun v => mass h v univ)).sum

open Classical in
def record (v : Plane → N) : Multiset (Plane → N) :=
  if ∃ x y, v x ≠ v y then {v} else 0

/-- The index lists the nonconstant spheres with multiplicities. All vertices,
including ghosts, carry a smooth limit and the matching value at infinity. -/
inductive Branch : (ℕ → Plane → N) → Plane → N → Multiset (Plane → N) → Prop
  | node {u : ℕ → Plane → N} {x : Plane} {a : N} {c : ℕ → Plane} {r : ℕ → ℝ} {v w : Plane → N} {T : Finset Plane} {A : Plane → Multiset (Plane → N)}
      (center : Tendsto c atTop (𝓝 x)) (positive : ∀ j, 0 < r j)
      (shrink : Tendsto r atTop (𝓝 0))
      (limit : SmoothLimit (↑T : Set Plane)ᶜ (fun j => zoom (u j) (c j) (r j)) v)
      (flat : FlatHarmonic h v univ) (back : FlatHarmonic h w univ)
      (transition : ∀ z : Plane, z ≠ 0 → w z = v ((‖z‖ ^ 2)⁻¹ • z))
      (matchValue : w 0 = a) (gap : Neck h u x c r)
      (children : ∀ y ∈ T, Branch (fun j => zoom (u j) (c j) (r j)) y (v y) (A y)) :
      Branch u x a (record v + ∑ y ∈ T, A y)

def InChart (g : RiemannianMetric M) (p : M) (e : OpenPartialHomeomorph M Plane) : Prop :=
  p ∈ e.source ∧ e p = 0 ∧ ContMDiffOn M.model 𝓘(ℝ, Plane) ∞ e e.source ∧
  ContMDiffOn 𝓘(ℝ, Plane) M.model ∞ e.symm e.target ∧
  ∀ x ∈ e.source, ∃ b : ℝ, 0 < b ∧ ∀ v w : Tangent M x,
    let L : Tangent M x →L[ℝ] Plane := mfderiv M.model 𝓘(ℝ, Plane) e x
    g.g x v w = b * ∑ i, L v i * L w i

def result : Prop := removal ∧
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N)
    (M : Manifold), Closed M → M.dim = 2 → ∀ (g : RiemannianMetric M)
    (P : ChartPartition M) (u : ℕ → M → N) (B : ℝ≥0∞), B ≠ ⊤ →
    (∀ j, MapEnergy.harmonic g h (u j) ∧ energyIntegral g h (u j) P univ ≤ B) →
    ∃ (φ : ℕ → ℕ) (v : M → N) (T : Finset M) (A : M → Multiset (Plane → N)),
      StrictMono φ ∧ MapEnergy.harmonic g h v ∧
      (∀ a : M, let e := extChartAt M.model a
        SmoothLimit (e.target ∩ e.symm ⁻¹' (↑T : Set M)ᶜ)
          (fun j => u (φ j) ∘ e.symm) (v ∘ e.symm)) ∧
      (∀ p ∈ T, ∃ e, InChart g p e ∧
        Branch h (fun j => u (φ j) ∘ e.symm) 0 (v p) (A p)) ∧
      (∀ w ∈ ∑ p ∈ T, A p, Sphere h w ∧ ∃ x y, w x ≠ w y) ∧
      Tendsto (fun j => energyIntegral g h (u (φ j)) P univ) atTop
        (𝓝 (energyIntegral g h v P univ + total h (∑ p ∈ T, A p)))

end IndexGeometry.GEO12.BubbleTree
