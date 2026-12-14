import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SphereUniqueness
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions

set_option autoImplicit false
noncomputable section

namespace Geo0701.SphereUniqueness

open SmoothManifolds (differential differential_spec differential_comp
  manifoldContDiff_id manifoldContDiff_comp)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  P202.SpaceFormData P202.MetricData P202.KillingHopfData
  P202.Geometry.KillingHopf
open P202.Geometry.KillingHopf.Transport (crossDifferential_unique)
open P202.Geometry.PiecewiseCurves (HasVelocityAt)
open P202.CurveConnectionData (HasVelocityWithinAt)

private theorem ambient_identity_smooth {n : ℕ} (A A' : EuclideanModel n) :
    IsSmoothMap A.manifold A'.manifold id := by
  have h := A.standard.trans A'.standard.symm
  unfold IsSmoothMap
  rw [← h]
  exact manifoldContDiff_id (⊤ : ℕ∞) _ A.manifold.smoothStructure.property.1

private theorem sphere_identity_smooth {n : ℕ} {a : ℝ} {A A' : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (B' : SphericalModel n a A') :
    IsSmoothMap B.manifold B'.manifold id := by
  have hinc := B'.inclusion
  have himm : SmoothManifolds.MapClassData.IsImmersion B'.manifold A'.manifold Subtype.val :=
    fun p => ((SmoothManifolds.MapClasses.smooth_tangent_invariants B'.manifold A'.manifold _ hinc.smooth p
      (hinc.differential p) (hinc.isDifferential p)).2.1).mpr (hinc.injective p)
  apply SmoothManifolds.SubmanifoldRestrictions.lift_through_immersion B.manifold A'.manifold B'.manifold
    Subtype.val id hinc.smooth himm continuous_id
  exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ A.manifold.smoothStructure.property.1.1
    Subtype.val id B.inclusion.smooth (ambient_identity_smooth A A')

/-- The ambient identity has the same coordinate representation on both
sides, by uniqueness of the derivative of an affine line. -/
private theorem ambient_identity_coordinates {n : ℕ} (A A' : EuclideanModel n)
    (p : E n) (v : TangentSpace A.manifold p) :
    A'.coordinates p (differential A.manifold A'.manifold id
      (ambient_identity_smooth A A') p v) = A.coordinates p v := by
  let w := A.coordinates p v
  let c := line p w
  have h0 : c 0 = p := by simp [c, line]
  have hd : HasDerivAt c w 0 :=
    (P202.Geometry.EuclideanSphericalModels.line_formula n p w).2.1 0
  have hcoord (q : E n) (hq : c 0 = q) (u : TangentSpace A.manifold q)
      (hu : A.coordinates q u = w) :
      A'.coordinates q (differential A.manifold A'.manifold id
        (ambient_identity_smooth A A') q u) = w := by
    subst q
    have hv := (A.velocity c 0 u).2 (hu.symm ▸ hd)
    obtain ⟨hc, e, he, hp, hder⟩ := hv
    have hv' : HasVelocityAt A.manifold c 0 u :=
      ⟨(continuousWithinAt_univ c 0).mp hc, e, he, hp, hder.hasDerivAt Filter.univ_mem⟩
    let h := ambient_identity_smooth A A'
    let L := differential A.manifold A'.manifold id h (c 0)
    have hv'' := HasVelocityAt.postcomp h hv' L (differential_spec A.manifold A'.manifold id h (c 0))
    obtain ⟨hc', e', he', hp', hder'⟩ := hv''
    have hv''' : HasVelocityWithinAt A'.manifold c Set.univ 0 (L u) :=
      ⟨hc'.continuousWithinAt, e', he', hp', hder'.hasDerivWithinAt⟩
    exact ((A'.velocity c 0 (L u)).mp hv''').unique hd
  exact hcoord p h0 v rfl

private theorem sphere_identity_preserves {n : ℕ} {a : ℝ} {A A' : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (B' : SphericalModel n a A') :
    IsMetricPreserving B.metric B'.metric id
      (differential B.manifold B'.manifold id (sphere_identity_smooth B B')) := by
  intro p v w
  let L := differential B.manifold B'.manifold id (sphere_identity_smooth B B') p
  let K := differential A.manifold A'.manifold id (ambient_identity_smooth A A') p.val
  have hL := differential_spec B.manifold B'.manifold id (sphere_identity_smooth B B') p
  have hK := differential_spec A.manifold A'.manifold id (ambient_identity_smooth A A') p.val
  have hleft : IsDifferential B.manifold A'.manifold Subtype.val p
      ((B'.inclusion.differential p).comp L) :=
    differential_comp B.manifold B'.manifold A'.manifold id Subtype.val
      (sphere_identity_smooth B B') B'.inclusion.smooth p L (B'.inclusion.differential p)
      hL (B'.inclusion.isDifferential p)
  have hright : IsDifferential B.manifold A'.manifold Subtype.val p
      (K.comp (B.inclusion.differential p)) :=
    differential_comp B.manifold A.manifold A'.manifold Subtype.val id
      B.inclusion.smooth (ambient_identity_smooth A A') p (B.inclusion.differential p) K
      (B.inclusion.isDifferential p) hK
  have hinc : IsSmoothMap B.manifold A'.manifold Subtype.val :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ A.manifold.smoothStructure.property.1.1
      Subtype.val id B.inclusion.smooth (ambient_identity_smooth A A')
  have heq := crossDifferential_unique B.manifold A'.manifold Subtype.val hinc p _ _ hleft hright
  have hvec (u : TangentSpace B.manifold p) :
      A'.coordinates p.val (B'.inclusion.differential p (L u)) =
        A.coordinates p.val (B.inclusion.differential p u) := by
    have huw := LinearMap.congr_fun heq u
    change B'.inclusion.differential p (L u) = K (B.inclusion.differential p u) at huw
    rw [huw]
    exact ambient_identity_coordinates A A' p.val (B.inclusion.differential p u)
  change pairing B'.metric p (L v) (L w) = pairing B.metric p v w
  rw [← B'.induced p (L v) (L w), ← B.induced p v w, A'.metric_standard,
    A.metric_standard, hvec v, hvec w]

theorem sphere_identity : Specs.SphereUniqueness.sphere_identity_type := by
  intro n hn a ha A A' B B'
  let : ConnectedSpace (Sphere n a) :=
    (P202.Geometry.EuclideanSphericalModels.model_topology n hn a ha).2.1
  let e : Sphere n a ≃ₜ Sphere n a := Homeomorph.refl _
  have hs := sphere_identity_smooth B B'
  have ht := sphere_identity_smooth B' B
  let L := differential B.manifold B'.manifold id hs
  let K := differential B'.manifold B.manifold id ht
  have hL := differential_spec B.manifold B'.manifold id hs
  have hK := differential_spec B'.manifold B.manifold id ht
  have hpres := sphere_identity_preserves B B'
  have hpres' := sphere_identity_preserves B' B
  refine ⟨{
    homeomorph := e
    smooth := hs
    smooth_inverse := ht
    linear := L
    differential := hL
    preserves := hpres
    distance := fun p q => le_antisymm
      (cross_metricPreserving_distance_le B.metric B'.metric id hs L hL hpres p q)
      (cross_metricPreserving_distance_le B'.metric B.metric id ht K hK hpres' p q)
  }, fun _ => rfl⟩

end Geo0701.SphereUniqueness
