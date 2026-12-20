import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.RoughLaplacian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

noncomputable section

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BoundaryData
open SmoothManifolds.ModelData (Euclidean sectionSupport)
open SmoothManifolds.SectionExtensionData (SmoothSection)
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.RicciData (IsOrthonormalBasis)
open P202.ScalarData (divergence)
open Geo0702.BundleData (ComplexStructure HermitianMetric IsHermitianConnection)
open Geo0702.RoughData
open MeasureTheory

namespace Specs.Geo0702.Spin.HermitianLaplacian

universe u v w

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}

/-- The Hermitian contraction over the real tangent slot. -/
def formPairingValue (g : RiemannianMetric S) (h : HermitianMetric J) (p : M)
    (T U : TangentSpace S p →ₗ[ℝ] E p) : ℂ :=
  metricTrace g p ((h.form p).compl₁₂ T U)

abbrev FormPairingType := type_of% (@formPairingValue.{u,v,w})

/-- Real and imaginary tangent fields present the complex current without
requiring a separate complexification of the tangent bundle. -/
def DivergenceIdentity (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B) : Prop :=
  IsLeviCivita g L → IsHermitianConnection J h C →
    ∃ V W : Field S,
      (∀ p x, Complex.mk (pairing g p (V.val p) x) (pairing g p (W.val p) x) =
        h.form p (s.val p) (T.val p x)) ∧
      (∀ p, Complex.mk (divergence L V p) (divergence L W p) =
        formPairingValue g h p ((sectionDerivative C s).val p) (T.val p) +
          h.form p (s.val p) (metricTrace g p (derivativeAt L C T p)))

/-- The same realified differential expressions are globally smooth and
are given by the negative covariant trace in any orthonormal frame. -/
def TraceFormulas (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B) : Prop :=
  SmoothSection B (connectionCodifferential g L C T) ∧
  SmoothSection B (roughLaplacian g L C s) ∧
  ∀ (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) (e : Fin n → Field S),
    IsOrthonormalBasis g p b → (∀ i, (e i).val p = b i) →
      connectionCodifferential g L C T p =
          -∑ i, (derivativeEvaluation L C T (e i) (e i)).val p ∧
      roughLaplacian g L C s p =
          -∑ i, ((C.cov (e i) (C.cov (e i) s)).val p - (C.cov (L.cov (e i) (e i)) s).val p)

def AdjointIdentity (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B) : Prop :=
  letI : MeasurableSpace M := borel M
  let f := fun p => formPairingValue g h p ((sectionDerivative C s).val p) (T.val p)
  let j := fun p => h.form p (s.val p) (connectionCodifferential g L C T p)
  Integrable f (Core.Volume.measureValue g) ∧ Integrable j (Core.Volume.measureValue g) ∧
    (∫ p, f p ∂Core.Volume.measureValue g) = ∫ p, j p ∂Core.Volume.measureValue g

def FormalAdjoint (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B) : Prop :=
  IsLeviCivita g L → IsHermitianConnection J h C →
    IsCompact (sectionSupport s.val ∩ Core.RoughLaplacian.formSupport T) →
    sectionSupport s.val ∩ Core.RoughLaplacian.formSupport T ⊆ (intrinsicBoundary S)ᶜ →
    AdjointIdentity g h L C s T

def CompactTestAdjoint (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (T : BundleOneForm B) : Prop :=
  IsLeviCivita g L → IsHermitianConnection J h C →
    IsCompact (sectionSupport s.val) → sectionSupport s.val ⊆ (intrinsicBoundary S)ᶜ →
    AdjointIdentity g h L C s T

def Energy (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B) (s : Section B) : Prop :=
  IsLeviCivita g L → IsHermitianConnection J h C →
    IsCompact (sectionSupport s.val) → sectionSupport s.val ⊆ (intrinsicBoundary S)ᶜ →
    letI : MeasurableSpace M := borel M
    let f := fun p => formPairingValue g h p ((sectionDerivative C s).val p)
      ((sectionDerivative C s).val p)
    let j := fun p => h.form p (roughLaplacian g L C s p) (s.val p)
    Integrable f (Core.Volume.measureValue g) ∧ Integrable j (Core.Volume.measureValue g) ∧
      ((∫ p, j p ∂Core.Volume.measureValue g) = ∫ p, f p ∂Core.Volume.measureValue g) ∧
      0 ≤ (∫ p, j p ∂Core.Volume.measureValue g).re ∧
      (∫ p, j p ∂Core.Volume.measureValue g).im = 0

def DivergenceIdentityType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}
    (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B) (s : Section B) (T : BundleOneForm B),
    DivergenceIdentity g h L C s T

def TraceFormulasType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}
    (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (C : Connection B) (s : Section B) (T : BundleOneForm B),
    TraceFormulas g L C s T

def FormalAdjointType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}
    (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B) (s : Section B) (T : BundleOneForm B),
    FormalAdjoint g h L C s T

def CompactTestAdjointType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}
    (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B) (s : Section B) (T : BundleOneForm B),
    CompactTestAdjoint g h L C s T

def EnergyType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}
    (g : RiemannianMetric S) (h : HermitianMetric J)
    (L : Connection (tangentBundle S)) (C : Connection B) (s : Section B),
    Energy g h L C s

end Specs.Geo0702.Spin.HermitianLaplacian
