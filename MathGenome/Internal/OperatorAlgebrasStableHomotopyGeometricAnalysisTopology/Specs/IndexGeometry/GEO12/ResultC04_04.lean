import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration

noncomputable section
open scoped Manifold ContDiff ENNReal Topology
open Filter
namespace IndexGeometry.GEO12.Variation
open Geometry MapEnergy Integration
variable {M N : Manifold} (g : RiemannianMetric M) (h : RiemannianMetric N)
  (P : ChartPartition M)

def integral (f : M → ℝ) := chartSum P (fun a x => f x * weight g a x)

def E (u : M → N) := (energyIntegral g h u P Set.univ).toReal

def field (F : ℝ → M → N) : Along (F 0) :=
  fun x => velocity (fun t => F t x) Set.univ 0

def admissible (F : ℝ → M → N) : Prop :=
  ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod M.model) N.model ∞
      (fun p : ℝ × M => F p.1 p.2) (I ×ˢ Set.univ) ∧
    ∀ t ∈ I, ∀ x ∈ M.model.boundary M, F t x = F 0 x

def admissible₂ (F : ℝ → ℝ → M → N) : Prop :=
  ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod M.model)) N.model ∞
      (fun p : ℝ × ℝ × M => F p.1 p.2.1 p.2.2) (I ×ˢ I ×ˢ Set.univ) ∧
    ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ M.model.boundary M, F s t x = F 0 0 x

def indexDensity (u : M → N) (V W : Along u) (e : ∀ x, Frame M x) (x : M) :=
  ∑ i, (h.g (u x) (pullbackDerivative h u V x (e x i))
      (pullbackDerivative h u W x (e x i)) -
    rm h (u x) (V x) (differential u x (e x i)) (differential u x (e x i)) (W x))

end IndexGeometry.GEO12.Variation

namespace Specs.IndexGeometry.GEO12.C0404
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.MapEnergy _root_.IndexGeometry.GEO12.Variation

/-- The compact source may have smooth boundary, including the empty boundary. -/
def first : Prop :=
  ∀ (M N : Manifold) [CompactSpace M] (g : RiemannianMetric M) (h : RiemannianMetric N)
    (P : ChartPartition M) (F : ℝ → M → N), admissible F →
    (∀ᶠ t in 𝓝 (0 : ℝ), energyIntegral g h (F t) P Set.univ ≠ ⊤) ∧
    HasDerivAt (fun t => E g h P (F t))
      (-(integral g P fun x => h.g (F 0 x) (field F x) (tension g h (F 0) x))) 0

def second : Prop :=
  ∀ (M N : Manifold) [CompactSpace M] (g : RiemannianMetric M) (h : RiemannianMetric N)
    (P : ChartPartition M) (F : ℝ → ℝ → M → N), admissible₂ F →
    harmonic g h (F 0 0) → ∀ e : ∀ x, Frame M x, (∀ x, gram g x (e x) = 1) →
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => E g h P (F s t)) 0) ∧
    HasDerivAt (fun s => deriv (fun t => E g h P (F s t)) 0)
      (integral g P (indexDensity h (F 0 0) (field (fun s => F s 0)) (field (F 0)) e)) 0

end Specs.IndexGeometry.GEO12.C0404
