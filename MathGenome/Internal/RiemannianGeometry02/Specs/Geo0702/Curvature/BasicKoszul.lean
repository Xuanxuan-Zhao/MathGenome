import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.SubmersionData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LeviCivita

set_option autoImplicit false

namespace Specs.Geo0702.Curvature.BasicKoszul

open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DistributionData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Specs.Geo0702.Curvature.SubmersionData

universe u

def SmoothProjections : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S}
    (hf : IsSmoothMap S T f),
    (∀ p, Function.Surjective (differential S T f hf p)) →
    ∀ {U : TopologicalSpace.Opens M} (X : localFieldValue S U),
      IsLocalField (tangentStructure S) U
        (fun p => verticalProjectionValue g hf p (X.val p)) ∧
      IsLocalField (tangentStructure S) U
        (fun p => horizontalProjectionValue g hf p (X.val p))

def RelatedBracket : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N}
    (hf : IsSmoothMap S T f)
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (X Y : localFieldValue S U) (X₀ Y₀ : localFieldValue T V),
    Set.MapsTo f U V →
    (∀ p ∈ U, differential S T f hf p (X.val p) = X₀.val (f p)) →
    (∀ p ∈ U, differential S T f hf p (Y.val p) = Y₀.val (f p)) →
    ∀ p ∈ U,
      differential S T f hf p ((localBracketValue X Y).val p) =
        (localBracketValue X₀ Y₀).val (f p)

def VerticalBasicBracket : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S}
    (hf : IsSmoothMap S T f)
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (W X : localFieldValue S U) (X₀ : localFieldValue T V),
    (∀ p ∈ U, W.val p ∈ verticalSpaceValue hf p) →
    basicHorizontalLiftValue g hf X X₀ →
    ∀ p ∈ U, (localBracketValue W X).val p ∈ verticalSpaceValue hf p

def HorizontalCovariantDerivative : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (hf : IsSmoothMap S T f),
    (∀ p, Function.Surjective (differential S T f hf p)) →
    (∀ (p : M) (v w : horizontalSpaceValue g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) =
        pairing g p v w) →
    ∀ (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T)),
    IsLeviCivita g C → IsLeviCivita h D →
    ∀ {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (X Y : localFieldValue S U) (X₀ Y₀ : localFieldValue T V),
    basicHorizontalLiftValue g hf X X₀ → basicHorizontalLiftValue g hf Y Y₀ →
    ∀ p ∈ U, differential S T f hf p
      (horizontalProjectionValue g hf p (localCov C X.val Y.val p)) =
        localCov D X₀.val Y₀.val (f p)

def VerticalCovariantDerivative : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (hf : IsSmoothMap S T f),
    (∀ p, Function.Surjective (differential S T f hf p)) →
    (∀ (p : M) (v w : horizontalSpaceValue g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) =
        pairing g p v w) →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (X Y : localFieldValue S U) (X₀ Y₀ : localFieldValue T V),
    basicHorizontalLiftValue g hf X X₀ → basicHorizontalLiftValue g hf Y Y₀ →
    ∀ p : U, verticalProjectionValue g hf p (localCov C X.val Y.val p) =
      oneillAValue g hf X Y p

def OneillSkew : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S}
    (hf : IsSmoothMap S T f) {U : TopologicalSpace.Opens M}
    (X Y : localFieldValue S U) (p : U),
      oneillAValue g hf X Y p = -oneillAValue g hf Y X p

def MixedCovariantDerivatives : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (hf : IsSmoothMap S T f),
    (∀ p, Function.Surjective (differential S T f hf p)) →
    (∀ (p : M) (v w : horizontalSpaceValue g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) =
        pairing g p v w) →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (W X Y : localFieldValue S U) (X₀ Y₀ : localFieldValue T V),
    (∀ p ∈ U, W.val p ∈ verticalSpaceValue hf p) →
    basicHorizontalLiftValue g hf X X₀ → basicHorizontalLiftValue g hf Y Y₀ →
    ∀ p : U,
      pairing g p (localCov C Y.val W.val p) (X.val p) =
        -pairing g p (W.val p) (oneillAValue g hf Y X p) ∧
      pairing g p (localCov C W.val Y.val p) (X.val p) =
        -pairing g p (W.val p) (oneillAValue g hf Y X p)

end Specs.Geo0702.Curvature.BasicKoszul
