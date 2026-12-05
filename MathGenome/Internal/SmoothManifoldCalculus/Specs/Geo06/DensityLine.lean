import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleRealization
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleMetrics
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.Densities

/-! D03.01 on the absolute dual of the actual top exterior power of each
germ tangent space. The ordinary boundary models use local ambient smoothness. -/
namespace Specs.Geo06.DensityLine

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.MetricVolumeData
  _root_.SmoothManifolds.DensityIntegrationData Bundle Module Set

universe u
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

/-- The density fiber is the submodule of absolute-homogeneous functions
on the actual top exterior power of the germ tangent space. -/
def densityLineType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
    (S : SmoothManifold n a M) → (p : M) → Submodule ℝ (DeterminantLine S p → ℝ)

def densityLineValue : densityLineType.{u} := @MetricVolumeData.DensityLine.{u}

/-- Evaluation on every ordered basis is a linear coordinate on the actual
absolute dual. All these coordinates identify the same nonnegative ray. -/
def fiber_evaluationType : Prop :=
  ∀ {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin n) ℝ V),
    ∃ e : densitySubmodule (⋀[ℝ]^n V) ≃ₗ[ℝ] ℝ,
      (∀ ρ, e ρ = tupleEvaluation ρ b) ∧
      ∀ ρ, 0 ≤ e ρ ↔ ∀ v : ⋀[ℝ]^n V, 0 ≤ ρ.val v

abbrev tuple_lawType := Specs.SmoothManifolds.Integration.Densities.tuple_lawType.{u}

/-- The smooth bundle structure uses evaluation in every ordered coordinate
frame. The coordinate in the one-dimensional model is indexed by `0`. -/
structure DensityBundle {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) where
  space : BundleSpace S 1 (TangentIndex S) (fun p => ↥(DensityLine S p))
  baseSet : letI := space.topology; ∀ i : TangentIndex S, space.bundle.baseSet i = i.val.source
  coordinates : letI := space.topology
    ∀ (K : FiberCoordinates S) (i : TangentIndex S) (p : i.val.source)
      (ρ : DensityLine S p.val),
      ((space.bundle.trivialization i) ⟨p.val, ρ⟩).2 0 =
        densityCoefficient K i.val i.property p ρ

/-- Smoothness as a section of the actual total space. -/
def IsSmoothSection {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (D : DensityBundle S) (ρ : DensityField S) : Prop :=
  letI := D.space.topology
  IsSmoothMap S D.space.bundle.totalManifold
    (fun p => (⟨p, ρ p⟩ : TotalSpace (Euclidean 1) (fun p => ↥(DensityLine S p))))

/-- The density line is a smooth rank-one bundle over every ordinary model,
with the intrinsic scalar smoothness test on all coordinate charts. -/
def exists_densityBundleType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M), ∃ D : DensityBundle S,
    ∀ ρ : DensityField S, IsSmoothSection D ρ ↔ IsSmoothDensity ρ

/-- The positive overlap multiplier takes coordinates in the first frame
to coordinates in the second, hence uses the inverse tangent transition. -/
def density_transitionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (K : FiberCoordinates S)
    (c d : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val),
    let factor := fun p : ↥(c.source ∩ d.source) =>
      |transitionDeterminant K d c hd hc ⟨p.val, p.property.2, p.property.1⟩|
    FrameData.VectorSmooth
      (openSubsetAtlas S.smoothStructure.val (c.source ∩ d.source)
        (c.open_source.inter d.open_source)) factor ∧
    ∀ (p : ↥(c.source ∩ d.source)) (ρ : DensityLine S p.val),
      0 < factor p ∧
      densityCoefficient K d hd ⟨p.val, p.property.2⟩ ρ =
        factor p * densityCoefficient K c hc ⟨p.val, p.property.1⟩ ρ

abbrev TangentMetric {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {TB : TangentBundleStructure S}
    (R : TangentRealization TB) :=
  letI := R.space.topology
  SmoothFiberMetric R.space.bundle

/-- Gram coefficients of the given metric, in the intrinsic coordinate frame. -/
def gramMatrix {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {TB : TangentBundleStructure S}
    {R : TangentRealization TB} (g : TangentMetric R)
    (K : FiberCoordinates S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (p : c.source) : Matrix (Fin n) (Fin n) ℝ :=
  letI := R.space.topology
  Matrix.of fun i j => g.form p.val
    ((K.equiv c hc p.val p.property).symm ((Pi.basisFun ℝ (Fin n)) i))
    ((K.equiv c hc p.val p.property).symm ((Pi.basisFun ℝ (Fin n)) j))

/-- The intrinsic normalization fixes the density on every determinant
vector without reference to coordinates or an orientation. -/
def IsInducedDensity {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {TB : TangentBundleStructure S}
    {R : TangentRealization TB} (g : TangentMetric R) (ρ : DensityField S) : Prop :=
  letI := R.space.topology
  ∀ p v, (ρ p).val v = Real.sqrt ((g.form p).exteriorPower n v v)

def metric_densityType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (TB : TangentBundleStructure S)
    (R : TangentRealization TB) (g : TangentMetric R),
    ∃! ρ : DensityField S, IsInducedDensity g ρ ∧ IsSmoothDensity ρ ∧
      IsPositiveDensity ρ ∧
      ∀ (K : FiberCoordinates S) (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
        (p : c.source), 0 < (gramMatrix g K c hc p).det ∧
        densityCoefficient K c hc p (ρ p.val) = Real.sqrt (gramMatrix g K c hc p).det

def metric_density_zeroType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold 0 a M) (TB : TangentBundleStructure S)
    (R : TangentRealization TB) (g : TangentMetric R) (ρ : DensityField S),
    IsInducedDensity g ρ →
    (∀ p, (ρ p).val ((exteriorPower.zeroEquiv ℝ (TangentSpace S p)).symm 1) = 1) ∧
    ∀ (K : FiberCoordinates S) (c : ModelChart 0 a M) (hc : c ∈ S.smoothStructure.val)
      (p : c.source), (gramMatrix g K c hc p).det = 1 ∧
        densityCoefficient K c hc p (ρ p.val) = 1

end

end Specs.Geo06.DensityLine
