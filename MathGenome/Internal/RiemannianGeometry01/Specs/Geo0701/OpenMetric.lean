import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenIsometry

set_option autoImplicit false

namespace Geo0701.Specs.OpenMetric

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData
open P202.MetricData P202.Geometry.KillingHopf.Transport

universe u v

/-- The metric on the open subtype, with its restricted atlas and the actual
tangent equivalences of the inclusion. -/
structure RestrictedMetric {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (U : Set M) (hU : IsOpen U) where
  manifold : SmoothManifold n .euclidean U
  restrictedAtlas : manifold.topologicalManifold.atlas =
    openSubsetAtlas S.smoothStructure.val U hU
  restrictedStructure : manifold.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
    (openSubsetAtlas S.smoothStructure.val U hU)
  metric : RiemannianMetric manifold
  inclusion : (p : U) → TangentSpace manifold p ≃ₗ[ℝ] TangentSpace S p.val
  inclusionDifferential : ∀ p, IsDifferential manifold S Subtype.val p (inclusion p).toLinearMap
  pullback : ∀ p a b, pairing metric p a b =
    pairing g p.val (inclusion p a) (inclusion p b)
  localIsometry : IsLocalIsometry metric g Subtype.val

def restrictedMetric_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (U : Set M) (hU : IsOpen U), Nonempty (RestrictedMetric g U hU)

/-- A diffeomorphism in both directions on the subtypes. Each intrinsic
differential preserves the restricted metric and intertwines the ambient
differential with the two inclusion differentials. -/
def restrictOpenIsometryType : Prop :=
  ∀ {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {U : Set M} {V : Set N} {f : M → N} {j : N → M}
    (hf : OpenIsometry.OpenIsometryValue g h U V f j)
    (R : RestrictedMetric g U hf.1) (Q : RestrictedMetric h V hf.2.1),
    let F : U → V := fun p => ⟨f p.val, hf.2.2.1 p.property⟩
    let J : V → U := fun q => ⟨j q.val, hf.2.2.2.1 q.property⟩
    Function.LeftInverse J F ∧ Function.LeftInverse F J ∧
    IsSmoothMap R.manifold Q.manifold F ∧ IsSmoothMap Q.manifold R.manifold J ∧
    (∀ p, ∃ K : TangentSpace R.manifold p →ₗ[ℝ] TangentSpace Q.manifold (F p),
      CrossDifferential R.manifold Q.manifold F p K ∧
      (∀ a b, pairing Q.metric (F p) (K a) (K b) = pairing R.metric p a b) ∧
      ∀ L, CrossDifferential S T f p.val L →
        (Q.inclusion (F p)).toLinearMap.comp K = L.comp (R.inclusion p).toLinearMap) ∧
    (∀ q, ∃ K : TangentSpace Q.manifold q →ₗ[ℝ] TangentSpace R.manifold (J q),
      CrossDifferential Q.manifold R.manifold J q K ∧
      (∀ a b, pairing R.metric (J q) (K a) (K b) = pairing Q.metric q a b) ∧
      ∀ L, CrossDifferential T S j q.val L →
        (R.inclusion (J q)).toLinearMap.comp K = L.comp (Q.inclusion q).toLinearMap)

end Geo0701.Specs.OpenMetric
