import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.RoughOperator
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Divergence
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles

set_option autoImplicit false

noncomputable section

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.BoundaryData
open SmoothManifolds.SectionExtensionData (SmoothSection)
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open SmoothManifolds.ModelData (sectionSupport)
open P202.RicciData (IsOrthonormalBasis)
open P202.ScalarData (divergence)
open Geo0702.RoughData
open MeasureTheory

namespace Specs.Geo0702.Core.RoughLaplacian

universe u v w

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

def formSupport (T : BundleOneForm B) : Set M := closure {p | T.val p ≠ 0}

def CodifferentialSmooth
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) : Prop :=
  SmoothSection B (connectionCodifferential g L C T)

def LaplacianSmooth
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) : Prop :=
  SmoothSection B (roughLaplacian g L C s)

def CodifferentialFrame
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) (p : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) (e : Fin n → Field S) : Prop :=
  IsOrthonormalBasis g p b → (∀ i, (e i).val p = b i) →
    connectionCodifferential g L C T p =
      -∑ i, (derivativeEvaluation L C T (e i) (e i)).val p

def PairingFrame
    (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (T U : BundleOneForm B) (p : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) : Prop :=
  IsOrthonormalBasis g p b →
    oneFormPairing g h p (T.val p) (U.val p) =
      ∑ i, h.form p (T.val p (b i)) (U.val p (b i))

/-- The field obtained by raising the index of the one-form pairing a section with T. -/
def IsPairingField (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (s : Section B) (T : BundleOneForm B) (V : Field S) : Prop :=
  ∀ (p : M) (x : TangentSpace S p),
    pairing g p (V.val p) x = h.form p (s.val p) (T.val p x)

def DivergenceIdentity
    (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B) : Prop :=
  IsLeviCivita g L → Geo0702.BundleData.IsMetricCompatible C h.form →
    ∃ V : Field S, IsPairingField g h s T V ∧
      ∀ p, divergence L V p = oneFormPairing g h p ((sectionDerivative C s).val p) (T.val p) -
        h.form p (s.val p) (connectionCodifferential g L C T p)

/-- The two integrands in the formal adjoint identity are integrable under the
interior compactness condition on the intersection of closed supports. -/
def FormalAdjoint
    (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B) : Prop :=
  IsLeviCivita g L → Geo0702.BundleData.IsMetricCompatible C h.form →
    IsCompact (sectionSupport s.val ∩ formSupport T) →
    sectionSupport s.val ∩ formSupport T ⊆ (intrinsicBoundary S)ᶜ →
    letI : MeasurableSpace M := borel M
    let f := fun p => oneFormPairing g h p ((sectionDerivative C s).val p) (T.val p)
    let k := fun p => h.form p (s.val p) (connectionCodifferential g L C T p)
    Integrable f (Volume.measureValue g) ∧ Integrable k (Volume.measureValue g) ∧
      (∫ p, f p ∂Volume.measureValue g) = ∫ p, k p ∂Volume.measureValue g

def ClosedEnergy
    (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (L : Connection (tangentBundle S)) (C : Connection B) (s : Section B) : Prop :=
  IsLeviCivita g L → Geo0702.BundleData.IsMetricCompatible C h.form → _root_.Geo0702.IsClosedManifold S →
    letI : MeasurableSpace M := borel M
    (∫ p, h.form p (roughLaplacian g L C s p) (s.val p) ∂Volume.measureValue g) =
      ∫ p, oneFormPairing g h p ((sectionDerivative C s).val p) ((sectionDerivative C s).val p)
        ∂Volume.measureValue g

def CodifferentialSmoothType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B), CodifferentialSmooth g L C T

def LaplacianSmoothType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B), LaplacianSmooth g L C s

def CodifferentialFrameType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) (p : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) (e : Fin n → Field S), CodifferentialFrame g L C T p b e

def PairingFrameType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (T U : BundleOneForm B) (p : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)), PairingFrame g h T U p b

def DivergenceIdentityType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B), DivergenceIdentity g h L C s T

def FormalAdjointType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B), FormalAdjoint g h L C s T

def ClosedEnergyType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (L : Connection (tangentBundle S)) (C : Connection B) (s : Section B), ClosedEnergy g h L C s

end Specs.Geo0702.Core.RoughLaplacian
