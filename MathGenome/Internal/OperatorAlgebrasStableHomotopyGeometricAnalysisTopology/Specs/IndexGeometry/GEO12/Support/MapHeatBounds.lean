import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Extrinsic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_04
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open scoped Manifold ContDiff
open Set MeasureTheory
namespace IndexGeometry.GEO12.MapHeatBounds
open Geometry MapEnergy Variation Heat Heat.C03_02 Extrinsic
variable {M N : Manifold}

def loss (g : RiemannianMetric M) (h : RiemannianMetric N) (P : ChartPartition M)
    (u : M → N) : ℝ :=
  Variation.integral g P fun x => h.g (u x) (tension g h u x) (tension g h u x)

def dissipationSpec : Prop :=
  ∀ {M N : Manifold}, Closed M → Closed N →
  ∀ (g : RiemannianMetric M) (h : RiemannianMetric N) (P : ChartPartition M)
    (I : Set ℝ) (F : ℝ → M → N), I.OrdConnected → 0 ∈ I → heatFlow g h I F →
  ∀ T ∈ I, 0 ≤ T →
    IntervalIntegrable (fun s => loss g h P (F s)) volume 0 T ∧
    E g h P (F T) + (∫ s in (0 : ℝ)..T, loss g h P (F s)) = E g h P (F 0)

def comparisonSpec : Prop :=
  ∀ {M N : Manifold}, Closed M → Closed N →
  ∀ (g : RiemannianMetric M) (h : RiemannianMetric N),
  (∀ y v w, rm h y v w w v ≤ 0) →
  ∃ C : ℝ, ∀ (P : ChartPartition M) (I : Set ℝ) (F : ℝ → M → N),
  I.OrdConnected → 0 ∈ I → heatFlow g h I F →
  (M.dim = 0 → ∀ t ∈ I, ∀ x, energyDensity g h (F t) x = 0) ∧
  (1 ≤ M.dim → ∀ μ : Volume g, (∃ K, Fundamental μ K) ∧
    ∀ K, Fundamental μ K → ∀ δ : ℝ, 0 < δ →
    BddAbove (Set.range (Function.uncurry (K δ))) ∧
    ∀ t ∈ I, δ ≤ t → ∀ x, energyDensity g h (F t) x ≤
      Real.exp (C * δ) * (⨆ z : M × M, K δ z.1 z.2) * E g h P (F 0))

def derivativeSpec : Prop :=
  ∀ {M N : Manifold}, Closed M → Closed N →
  ∀ (g : RiemannianMetric M) (h : RiemannianMetric N),
  (∀ y v w, rm h y v w w v ≤ 0) →
  ∀ (I : Set ℝ) (F : ℝ → M → N), I.OrdConnected → 0 ∈ I → heatFlow g h I F →
  ∀ (n : ℕ) (e : N → Ambient n), ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e →
  ∀ δ : ℝ, 0 < δ → ∀ (a : M) (B : Set (Model M)), IsCompact B →
  B ⊆ (extChartAt M.model a).target → ∀ k : ℕ, ∃ C : ℝ,
  ∀ t ∈ I, 2 * δ ≤ t → ∀ z ∈ B,
    ‖iteratedFDeriv ℝ k (e ∘ F t ∘ (extChartAt M.model a).symm) z‖ ≤ C

end IndexGeometry.GEO12.MapHeatBounds
