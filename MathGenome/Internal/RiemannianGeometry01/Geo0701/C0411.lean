import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0411
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CartanHadamard

set_option autoImplicit false

namespace Geo0701.C0411

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  P202.ExponentialData P202.Geometry
open Specs.Geo0701.C0411

universe u

theorem exponential_covering : exponentialCoveringType.{u} := by
  intro n M _ _ S g C hC R hR hK hcomplete
  refine ⟨ExponentialNormalCoordinates.family_exists S C, ?_⟩
  intro F hF p
  obtain ⟨A⟩ := ExponentialPullbackComplete.affine_model_exists S p
  exact ⟨A, CartanHadamard.exponential_covering S g C hC R hR hK hcomplete F hF p A⟩

theorem simply_connected : simplyConnectedType.{u} := by
  intro n M _ _ _ S g C hC R hR hK hcomplete F hF p
  exact ⟨CartanHadamard.exponential_diffeomorphism S g C hC R hR hK hcomplete F hF p,
    CartanHadamard.unique_minimizers S g C hC R hR hK hcomplete F hF p⟩

theorem universal_cover : universalCoverType.{u} := by
  intro n M _ _ S g C hC R hR hK hcomplete
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  have hlift (E : Type u) [TopologicalSpace E] [SimplyConnectedSpace E] (π : E → M)
      (hπ : P202Specs.Topology.Covering π) : HasCompleteLiftedGeometry S g π := by
    obtain ⟨T, hAtlas, hCover, hMetric, _, hEuclidean⟩ :=
      CartanHadamard.universal_cover S g C hC R hR hK hcomplete F hF E π hπ
    exact ⟨T, hAtlas, hCover, hMetric, hEuclidean⟩
  refine ⟨?_, hlift⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨A⟩ := ExponentialPullbackComplete.affine_model_exists S p
  let _ := A.topology
  let _ := CartanHadamard.affine_simplyConnected A
  have hCover :=
    (CartanHadamard.exponential_covering S g C hC R hR hK hcomplete F hF p A).2.1
  exact ⟨TangentSpace S p, A.topology, fiberExponential F p, inferInstance,
    hlift (TangentSpace S p) (fiberExponential F p) hCover⟩

end Geo0701.C0411
