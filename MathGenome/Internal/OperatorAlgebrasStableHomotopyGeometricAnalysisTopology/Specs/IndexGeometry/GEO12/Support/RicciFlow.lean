import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Filter
namespace IndexGeometry.GEO12.RicciFlow
open Geometry
variable {M : Manifold}
local instance (M : Manifold) : MeasurableSpace M := borel M

/-- The Riemannian measure, presented with its chart formula. -/
structure Volume (g : RiemannianMetric M) where
  density : PositiveDensity M
  metric : density.value = volumeDensity g
  measure : Sobolev.DensityMeasure density

/-- Smoothness jointly in time and space, tested on time-independent local fields. -/
def SmoothMetrics (g : ℝ → RiemannianMetric M) (I : Set ℝ) : Prop :=
  ∀ U : Set M, IsOpen U → ∀ X Y, VectorFieldOn M U X → VectorFieldOn M U Y →
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).g p.2 (X p.2) (Y p.2)) (I ×ˢ U)

def IsFlow (g : ℝ → RiemannianMetric M) (I : Set ℝ) : Prop :=
  SmoothMetrics g I ∧ ∀ t ∈ I, ∀ (x : M) (v w : Tangent M x),
    HasDerivWithinAt (fun s => (g s).g x v w) (-2 * ricci (g t) x v w) I t

/-- Full contraction of the covariant four-tensor with itself. -/
def rmNorm (g : RiemannianMetric M) (x : M) : ℝ :=
  Real.sqrt (traceMetric g x fun a a' => traceMetric g x fun b b' =>
    traceMetric g x fun c c' => traceMetric g x fun d d' =>
      rm g x a b c d * rm g x a' b' c' d')

def TypeIBound (g : ℝ → RiemannianMetric M) (T C : ℝ) : Prop :=
  ∀ t ∈ Set.Ico 0 T, ∀ x : M, rmNorm (g t) x ≤ C / (T - t)

def ClosedTypeI (g : ℝ → RiemannianMetric M) (T : ℝ) : Prop :=
  Closed M ∧ ConnectedSpace M ∧ 0 < T ∧ IsFlow g (Set.Ico 0 T) ∧
    ∃ C : ℝ, TypeIBound g T C

def SingularPoint (g : ℝ → RiemannianMetric M) (T : ℝ) (p : M) : Prop :=
  ∃ (q : ℕ → M) (t : ℕ → ℝ) (c : ℝ), 0 < c ∧ Tendsto q atTop (𝓝 p) ∧
    StrictMono t ∧ Tendsto t atTop (𝓝 T) ∧
    ∀ i, t i ∈ Set.Ico 0 T ∧ c / (T - t i) ≤ rmNorm (g (t i)) (q i)

def ConjugateHeat (g : ℝ → RiemannianMetric M) (I : Set ℝ) (u : ℝ → M → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => u p.1 p.2) (I ×ˢ Set.univ) ∧
  ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => u s x)
    (-laplacian (g t) (u t) x + scalar (g t) x * u t x) I t

def backwardTime (b t : ℝ) := b - t

/-- Time slices at positive backward time. -/
def density (τ : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  (4 * Real.pi * τ) ^ (-(M.dim : ℝ) / 2) * Real.exp (-f x)

def potential (τ : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  -Real.log (u x) - (M.dim : ℝ) / 2 * Real.log (4 * Real.pi * τ)

def gradSq (g : RiemannianMetric M) (f : M → ℝ) (x : M) : ℝ :=
  g.g x (gradient g f x) (gradient g f x)

def defect (g : RiemannianMetric M) (τ : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  (τ * (2 * laplacian g f x - gradSq g f x + scalar g x) + f x - M.dim) *
    density τ f x

def Normalized {g : RiemannianMetric M} (V : Volume g) (u : M → ℝ) : Prop :=
  ScalarOn M Set.univ u ∧ (∀ x, 0 < u x) ∧ (∫ x, u x ∂V.measure.μ) = 1

def entropy (g : RiemannianMetric M) (V : Volume g) (τ : ℝ) (f : M → ℝ) : ℝ :=
  ∫ x, (τ * (scalar g x + gradSq g f x) + f x - M.dim) * density τ f x ∂V.measure.μ

/-- D04.04 on closed manifolds, τ > 0. -/
def mu (g : RiemannianMetric M) (V : Volume g) (τ : ℝ) : ℝ :=
  sInf {w | ∃ u : M → ℝ, Normalized V u ∧ w = entropy g V τ (potential τ u)}

/-- Real H¹ representatives with a distributional gradient. Interior tests
avoid imposing any boundary condition. -/
structure H1 {g : RiemannianMetric M} (V : Volume g) where
  z : M → ℝ
  grad : TangentField M
  square : MemLp z 2 V.measure.μ
  measurable : ∀ a : M, AEStronglyMeasurable (fun x => components a x (grad x))
    (V.measure.μ.restrict (Sobolev.chart a).source)
  energy : Integrable (fun x => g.g x (grad x) (grad x)) V.measure.μ
  weak : ∀ X : TangentField M, VectorFieldOn M Set.univ X →
    IsCompact (closure {x | X x ≠ 0}) →
    closure {x | X x ≠ 0} ⊆ M.model.interior M →
    (∫ x, g.g x (grad x) (X x) ∂V.measure.μ) =
      -(∫ x, z x * divergence g X x ∂V.measure.μ)

/-- D04.A06 for ∫ z² = 1. Real.log 0 = 0. -/
def W (g : RiemannianMetric M) (V : Volume g) (τ : ℝ) (z : H1 V) : ℝ :=
  (∫ x, 4 * τ * g.g x (z.grad x) (z.grad x) + τ * scalar g x * (z.z x)^2 -
    (z.z x)^2 * Real.log ((z.z x)^2) ∂V.measure.μ) -
    (M.dim : ℝ) / 2 * Real.log (4 * Real.pi * τ) - M.dim

end IndexGeometry.GEO12.RicciFlow

namespace Specs.IndexGeometry.GEO12.RicciFlow
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.RicciFlow
def VolumeType := {M : Manifold} → RiemannianMetric M → Type
def VolumeValue : VolumeType := @_root_.IndexGeometry.GEO12.RicciFlow.Volume
def SmoothMetricsType := {M : Manifold} → (ℝ → RiemannianMetric M) → Set ℝ → Prop
def SmoothMetricsValue : SmoothMetricsType := @_root_.IndexGeometry.GEO12.RicciFlow.SmoothMetrics
def IsFlowType := {M : Manifold} → (ℝ → RiemannianMetric M) → Set ℝ → Prop
def IsFlowValue : IsFlowType := @_root_.IndexGeometry.GEO12.RicciFlow.IsFlow
def rmNormType := {M : Manifold} → RiemannianMetric M → M → ℝ
def rmNormValue : rmNormType := @_root_.IndexGeometry.GEO12.RicciFlow.rmNorm
def TypeIBoundType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → ℝ → Prop
def TypeIBoundValue : TypeIBoundType := @_root_.IndexGeometry.GEO12.RicciFlow.TypeIBound
def ClosedTypeIType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → Prop
def ClosedTypeIValue : ClosedTypeIType := @_root_.IndexGeometry.GEO12.RicciFlow.ClosedTypeI
def SingularPointType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → M → Prop
def SingularPointValue : SingularPointType := @_root_.IndexGeometry.GEO12.RicciFlow.SingularPoint
def ConjugateHeatType := {M : Manifold} → (ℝ → RiemannianMetric M) → Set ℝ → (ℝ → M → ℝ) → Prop
def ConjugateHeatValue : ConjugateHeatType := @_root_.IndexGeometry.GEO12.RicciFlow.ConjugateHeat
def backwardTimeType := ℝ → ℝ → ℝ
def backwardTimeValue : backwardTimeType := @_root_.IndexGeometry.GEO12.RicciFlow.backwardTime
def densityType := {M : Manifold} → ℝ → (M → ℝ) → M → ℝ
def densityValue : densityType := @_root_.IndexGeometry.GEO12.RicciFlow.density
def potentialType := {M : Manifold} → ℝ → (M → ℝ) → M → ℝ
def potentialValue : potentialType := @_root_.IndexGeometry.GEO12.RicciFlow.potential
def gradSqType := {M : Manifold} → RiemannianMetric M → (M → ℝ) → M → ℝ
def gradSqValue : gradSqType := @_root_.IndexGeometry.GEO12.RicciFlow.gradSq
def defectType := {M : Manifold} → RiemannianMetric M → ℝ → (M → ℝ) → M → ℝ
def defectValue : defectType := @_root_.IndexGeometry.GEO12.RicciFlow.defect
def NormalizedType := {M : Manifold} → {g : RiemannianMetric M} → Volume g → (M → ℝ) → Prop
def NormalizedValue : NormalizedType := @_root_.IndexGeometry.GEO12.RicciFlow.Normalized
def entropyType := {M : Manifold} → (g : RiemannianMetric M) → Volume g → ℝ → (M → ℝ) → ℝ
def entropyValue : entropyType := @_root_.IndexGeometry.GEO12.RicciFlow.entropy
def muType := {M : Manifold} → (g : RiemannianMetric M) → Volume g → ℝ → ℝ
def muValue : muType := @_root_.IndexGeometry.GEO12.RicciFlow.mu
def H1Type := {M : Manifold} → {g : RiemannianMetric M} → Volume g → Type
def H1Value : H1Type := @_root_.IndexGeometry.GEO12.RicciFlow.H1
def WType := {M : Manifold} → (g : RiemannianMetric M) → (V : Volume g) → ℝ → H1 V → ℝ
def WValue : WType := @_root_.IndexGeometry.GEO12.RicciFlow.W
end Specs.IndexGeometry.GEO12.RicciFlow
