import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaJet
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.VolumeFirstVariation

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace Specs.Geo0702.Variation.AreaDensity

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open P202.RicciData (IsOrthonormalBasis)
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
  Specs.Geo0702.Variation.AreaJet

universe u

def matrixDerivative {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun j k => deriv (fun t => A t j k) s)

def SqrtDetSecond : Prop :=
  ∀ {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ),
    A 0 = 1 →
    (∀ j k, ContDiffAt ℝ (2 : ℕ∞) (fun t => A t j k) 0) →
    HasDerivAt (deriv (fun t => Real.sqrt (A t).det))
      ((deriv (fun t => (matrixDerivative A t).trace) 0) / 2 -
        (matrixDerivative A 0 * matrixDerivative A 0).trace / 2 +
        ((matrixDerivative A 0).trace)^2 / 4) 0

def EmptyDeterminant : Prop :=
  ∀ A : Matrix (Fin 0) (Fin 0) ℝ, A.det = 1

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {F : M → N}

def relativeAreaDensity (V : SupportedVariation S T F)
    (g : RiemannianMetric S) (h : RiemannianMetric T) (s : ℝ) (p : M) : ℝ :=
  P202.Geometry.VolumeFirstVariation.densityRatio g
    (P202.VolumeData.density (sliceMetric V h s)) p

def RelativeAreaDensitySmooth : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F)
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (s₀ : ℝ), s₀ ∈ V.variation.domain → ∀ p : M,
    ∃ (c : ModelChart n a M) (_ : c ∈ S.smoothStructure.val)
      (O : Set M), IsOpen O ∧ p ∈ O ∧ O ⊆ c.source ∧
    ∃ (W : Set (ℝ × Euclidean n)) (r : ℝ × Euclidean n → ℝ),
      IsOpen W ∧ (s₀, (c p).val) ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) r W ∧
      ∀ t ∈ V.variation.domain, ∀ q ∈ O, (t, (c q).val) ∈ W →
        relativeAreaDensity V g h t q = r (t, (c q).val)

def RelativeAreaDensityGram : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F)
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
    IsOrthonormalBasis g p e → ∀ s : ℝ,
      relativeAreaDensity V g h s p =
        Real.sqrt (Matrix.of (fun j k => gramEntry V h p e j k s)).det

def MinimalGramTrace : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (V : SupportedVariation S T F)
    (ν : UnitNormal G) (f : NormalTest S), HasNormalVelocity V ν f →
    IsMinimal G → ∀ (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
      IsOrthonormalBasis g p e →
        (matrixDerivative (fun s => Matrix.of (fun j k => gramEntry V h p e j k s)) 0).trace = 0

def RelativeAreaDensitySecond : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (V : SupportedVariation S T F)
    (ν : UnitNormal G) (f : NormalTest S), HasNormalVelocity V ν f →
    IsMinimal G → ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∃ Y : Field S,
      (∀ p, Y.val p = tangentProjection i G.ambientMetric G.splitting p (acceleration G V p)) ∧
      ∀ p : M, HasDerivAt (deriv (fun s => relativeAreaDensity V g h s p))
        (indexIntegrand ν f p + divergence C Y p) 0

end Specs.Geo0702.Variation.AreaDensity
