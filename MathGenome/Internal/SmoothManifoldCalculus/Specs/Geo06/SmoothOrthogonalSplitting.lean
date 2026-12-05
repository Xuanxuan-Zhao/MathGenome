import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleQuotients
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleMetrics
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.MetricSplittings

/-! The orthogonal complement, exact-sequence splitting and metric duality
in GEO-06 C02.06(e). The bundles and all fiber maps are over the given base. -/

set_option autoImplicit false

namespace Specs.Geo06.SmoothOrthogonalSplitting

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.MetricSplittingData _root_.SmoothManifolds.QuotientData Bundle
open Specs.Geo06.ConstantRankBundleMorphisms (IsSmoothSubbundleValue SmoothBundleMorphismValue)

universe u v w z t x y

/-- The actual metric complement is a smooth summand, the projection onto
`K` along that complement is smooth, and restriction of the canonical
quotient map identifies the complement with the actual quotient bundle.
The same restriction works with any smooth quotient on those fibers. -/
def orthogonal_splittingType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (g : SmoothFiberMetric B)
    (K : (p : M) → Submodule ℝ (E p)) (k : ℕ),
    IsSmoothSubbundleValue B k K →
    ∃ W : OrthogonalSplitting B g K k,
      (letI := W.left.topology
       ∃ P : SmoothBundleMorphismValue B W.left.bundle,
         ∀ p v, v - (P.linearMap p v).val ∈ orthogonal B g K p) ∧
      Nonempty (SmoothQuotient.{u,v,w,z,t} B K k) ∧
      ∀ Q : SmoothQuotient.{u,v,w,z,t} B K k,
        letI := W.right.topology
        letI := Q.topology
        ∃ e : SmoothBundleIso W.right.bundle Q.bundle,
          ∀ p v, e.equiv p v = quotientProjection K p v.val

/-- A fiberwise short exact sequence splits by a smooth right inverse taking
values in the metric orthogonal complement of the image of the injection.
The shared direct sum carries the canonical smooth isomorphism onto the
middle bundle. -/
def shortExact_splittingType : Prop :=
  ∀ {n l r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type t} {κ : Type v} {τ : Type y}
    {L : M → Type z} {E : M → Type w} {F : M → Type x}
    [∀ p, AddCommGroup (L p)] [∀ p, Module ℝ (L p)]
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (TotalSpace (Euclidean l) L)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    [TopologicalSpace (TotalSpace (Euclidean s) F)]
    (A : SmoothVectorBundle S l ι L) (B : SmoothVectorBundle S r κ E)
    (D : SmoothVectorBundle S s τ F)
    (i : SmoothBundleMorphismValue A B) (q : SmoothBundleMorphismValue B D),
    (∀ p, Function.Injective (i.linearMap p)) →
    (∀ p, Function.Surjective (q.linearMap p)) →
    (∀ p, LinearMap.range (i.linearMap p) = LinearMap.ker (q.linearMap p)) →
    ∃ g : SmoothFiberMetric B, ∃ t : SmoothBundleMorphismValue D B,
      (∀ p, (q.linearMap p).comp (t.linearMap p) = LinearMap.id) ∧
      (∀ p v, t.linearMap p v ∈ orthogonal B g (fun p => LinearMap.range (i.linearMap p)) p) ∧
      ∃ V : DirectSumBundle A D, letI := V.space.topology
        ∃ e : SmoothBundleIso V.space.bundle B,
          ∀ p v, e.equiv p v = i.linearMap p v.1 + t.linearMap p v.2

/-- The metric identifies the bundle smoothly with its shared fiber dual
by sending each vector to the covector given by pairing with it. This also
includes the tangent-to-cotangent identification on the original total spaces. -/
abbrev metric_dualityType : Prop :=
  Specs.SmoothManifolds.Ch05.MetricSplittings.metric_dualityType.{u,v,w}

end Specs.Geo06.SmoothOrthogonalSplitting
