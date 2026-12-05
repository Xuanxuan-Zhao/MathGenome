import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DistributionInvolutivity
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.Frobenius
import Mathlib.Analysis.Normed.Lp.PiLp

/-! The local coordinate and plaque assertions of GEO-06 C06.08. -/

set_option autoImplicit false

namespace Specs.Geo06.FrobeniusCoordinates

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.DistributionData _root_.SmoothManifolds.FrobeniusData
open Specs.Geo06.DistributionInvolutivity (IsIntegralImmersion HasIntegralImmersionThrough)
open Set

universe u

abbrev adapted_coordinatesType : Prop :=
  Specs.SmoothManifolds.Ch08.Frobenius.adapted_coordinatesType.{u}

/-- Around each point, the adapted chart can be chosen with target the product
of positive-radius Euclidean balls centered at its coordinates. -/
def adapted_product_coordinatesType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k), IsInvolutive D →
    ∀ p : M, ∃ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (hk : k ≤ n),
      p ∈ e.source ∧ IsAdaptedChart D e he ∧
      ∃ (r s : ℝ), 0 < r ∧ 0 < s ∧
        ∀ x : ModelSpace n .euclidean, x ∈ e.target ↔
          WithLp.toLp 2 (fun i : Fin k => x.val (Fin.castLE hk i)) ∈
            Metric.ball (WithLp.toLp 2 (fun i : Fin k => (e p).val (Fin.castLE hk i))) r ∧
          WithLp.toLp 2 (transverseCoordinates k x.val) ∈
            Metric.ball (WithLp.toLp 2 (transverseCoordinates k (e p).val)) s

/-- The slice has the ambient subspace topology. Its smooth integral inclusion
satisfies the shared integral-immersion predicate. If the slice is nonempty,
the longitudinal coordinates form a full chart in its smooth atlas. -/
def integral_slicesType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val), IsAdaptedChart D e he →
    ∀ z : Euclidean (n-k),
      let A := coordinateSlice e k z
      ∃ T : SmoothManifold k .euclidean A,
        IsSmoothMap T S (Subtype.val : A → M) ∧
        IsIntegralImmersion D T.smoothStructure.val (Subtype.val : A → M) ∧
        (Nonempty A → ∃ (hk : k ≤ n) (c : ModelChart k .euclidean A),
          c ∈ T.smoothStructure.val ∧ c.source = univ ∧
          ∀ q : A, (c q).val = fun i : Fin k => (e q.val).val (Fin.castLE hk i))

/-- The smooth Euclidean plaques supply pointwise witnesses in the common
integral-immersion class. -/
def integral_immersions_throughType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k),
    HasAdaptedCoordinates D → ∀ p : M, HasIntegralImmersionThrough.{u,u} D p

end Specs.Geo06.FrobeniusCoordinates
