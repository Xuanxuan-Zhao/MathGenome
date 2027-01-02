import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
open P202.MetricData P202.CurvatureData
open scoped ContDiff
namespace IndexGeometry.GEO12.NormalBounds

variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}

/-- The first slot is the outermost covariant differentiation direction. -/
def curvatureJet (g : P202.MetricData.RiemannianMetric S) (C : Connection (tangentBundle S))
    (T : CurvatureTensor S) : (k : ℕ) → (Fin (4+k) → Field S) → X → ℝ
  | 0, V, p => curvatureForm g T p ((V 0).val p) ((V 1).val p) ((V 2).val p) ((V 3).val p)
  | k+1, V, p =>
    let W : Fin (4+k) → Field S := fun i => V i.succ
    scalarDerivative S (curvatureJet g C T k W) p ((V 0).val p) -
      ∑ i, curvatureJet g C T k (Function.update W i (C.cov (V 0) (W i))) p

def CurvatureBounds (g : P202.MetricData.RiemannianMetric S) (C : Connection (tangentBundle S))
    (T : CurvatureTensor S) (K : ℕ → ℝ) : Prop :=
  ∀ k (V : Fin (4+k) → Field S) (p : X),
    (∀ i, tangentNorm g p ((V i).val p) ≤ 1) → |curvatureJet g C T k V p| ≤ K k

def NormalRadius (g : P202.MetricData.RiemannianMetric S) (F : CurveFamily (Phase S)) (ρ : ℝ) : Prop :=
  ∀ p (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n), IsOrthonormalCoordinates g p E →
    ∃ c, IsNormalChart g F p E ρ c

def coefficients (g : P202.MetricData.RiemannianMetric S) (c : ModelChart n .euclidean X)
    (hc : c ∈ S.smoothStructure.val) (x : Euclidean n) : Matrix (Fin n) (Fin n) ℝ :=
  metricMatrix g ⟨c,hc⟩ (c.symm ⟨x, by simp [modelSet]⟩)

def Controlled (U : Set (Euclidean n)) (B : ℕ → ℝ)
    (a : Euclidean n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) U ∧
    ∀ k x, x ∈ U → ‖iteratedFDeriv ℝ k (fun y => a y i j) x‖ ≤ B k

end IndexGeometry.GEO12.NormalBounds

namespace Specs.IndexGeometry.GEO12.NormalBounds
open _root_.IndexGeometry.GEO12.NormalBounds

/-- Uniform over the entire class with the indicated dimension, normal radius
and curvature bounds. The base point can be arbitrary. -/
def estimate : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 0 < ρ → ∀ K : ℕ → ℝ,
  ∃ (r : ℝ) (B : ℕ → ℝ), 0 < r ∧ r < ρ ∧
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (S : SmoothManifold n .euclidean X) (g : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)) (T : CurvatureTensor S) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → RepresentsCurvature C T → P202.GeodesicData.IsMaximalFamily S C F →
    NormalRadius g F ρ → CurvatureBounds g C T K →
    ∀ p (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n), IsOrthonormalCoordinates g p E →
    ∀ c (hc : IsNormalChart g F p E ρ c),
      let U := {x : Euclidean n | tangentNorm g p (E.symm x) < r}
      let a := coefficients g c hc.2.1
      Controlled U B a ∧ Controlled U B (fun x => (a x)⁻¹)

end Specs.IndexGeometry.GEO12.NormalBounds
