import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ImmersionNormalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothOrthogonalSplitting

/-! The metric representative of the normal quotient in GEO-06 D02.01. -/

set_option autoImplicit false

namespace Specs.Geo06.MetricImmersionNormal

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.MetricSplittingData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.QuotientData
  _root_.SmoothManifolds.TangentData
open _root_.Bundle
open Specs.Geo06.ImmersionNormalBundle (NormalBundleValue)
open Specs.Geo06.ManifoldMapClasses (IsImmersionValue)

universe u

/-- A smooth immersion of boundaryless manifolds has a normal quotient.
For any such quotient and any smooth metric on the pulled-back tangent
bundle, the actual orthogonal complement is a smooth subbundle. Its
identification with the normal bundle is restriction of the quotient map. -/
def metric_normalType : Prop :=
  ∀ {m n : ℕ} {N M : Type u} [TopologicalSpace N] [TopologicalSpace M]
    (T : SmoothManifold m .euclidean N) (S : SmoothManifold n .euclidean M)
    (i : N → M),
    IsSmoothMap T S i →
    IsImmersionValue T.smoothStructure.val S.smoothStructure.val i →
    Nonempty (NormalBundleValue T S i) ∧
    ∀ R : NormalBundleValue T S i,
      letI := R.ambientRealization.space.topology
      letI := R.pullback.space.topology
      let B := R.pullback.space.bundle
      let K : (p : N) → Submodule ℝ (TangentSpace S (i p)) :=
        fun p => LinearMap.range (R.differential p)
      ∀ g : SmoothFiberMetric B,
        let C := orthogonal B g K
        IsSmoothSubbundle B (n - m) C ∧
        (∀ p, IsCompl (K p) (C p)) ∧
        ∃ H : BundleSpace T (n - m) N (fun p => C p),
          letI := H.topology
          letI := R.quotient.topology
          IsSmoothMap H.bundle.totalManifold B.totalManifold
            (fun q => (⟨q.proj, q.snd.val⟩ : TotalSpace (Euclidean n) _)) ∧
          ∃ e : SmoothBundleIso H.bundle R.quotient.bundle,
            ∀ p v, e.equiv p v =
              quotientProjection (E := fun p => TangentSpace S (i p)) K p v.val

end Specs.Geo06.MetricImmersionNormal
