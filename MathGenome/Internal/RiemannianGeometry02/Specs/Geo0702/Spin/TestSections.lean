import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Volume
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.TestSections

open _root_.SmoothManifolds (ModelKind isOpen_manifoldInterior)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BoundaryData
open _root_.Geo0702.BundleData P202.ConnectionData P202.MetricData MeasureTheory

universe u v w

section
variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}

/-- The pairing on the interior extended by zero for integration against the
ambient Riemannian measure. The test is a smooth section with compact support
contained in the interior, represented on the ambient manifold by zero extension. -/
def pairing (H : HermitianMetric J)
    (s : LocalSection B (manifoldInterior S) (isOpen_manifoldInterior S))
    (t : Section B) (p : M) : ℂ :=
  open Classical in
  if hp : p ∈ manifoldInterior S then H.form p (s.val ⟨p, hp⟩) (t.val p) else 0

end

/-- Both components of the pairing against a compact interior test can be integrated. -/
def PairingIntegrable : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}
    (g : RiemannianMetric S) (H : HermitianMetric J)
    (s : LocalSection B (manifoldInterior S) (isOpen_manifoldInterior S))
    (t : Section B), letI : MeasurableSpace M := borel M
    IsCompact (sectionSupport t.val) → sectionSupport t.val ⊆ manifoldInterior S →
    Integrable (pairing H s t) (_root_.Specs.Geo0702.Core.Volume.measureValue g)

/-- A smooth section on the interior is determined by both components of all
integrated Hermitian pairings with compactly supported smooth interior tests. -/
def EqOfTestPairings : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}
    (g : RiemannianMetric S) (H : HermitianMetric J)
    (s₁ s₂ : LocalSection B (manifoldInterior S) (isOpen_manifoldInterior S)),
    letI : MeasurableSpace M := borel M
    let μ := _root_.Specs.Geo0702.Core.Volume.measureValue g
    (∀ t : Section B, IsCompact (sectionSupport t.val) →
      sectionSupport t.val ⊆ manifoldInterior S →
      (∫ p, (pairing H s₁ t p).re ∂μ) = (∫ p, (pairing H s₂ t p).re ∂μ) ∧
      (∫ p, (pairing H s₁ t p).im ∂μ) = (∫ p, (pairing H s₂ t p).im ∂μ)) →
    s₁ = s₂

end Specs.Geo0702.Spin.TestSections
