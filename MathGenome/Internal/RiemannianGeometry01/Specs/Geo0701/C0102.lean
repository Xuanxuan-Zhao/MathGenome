import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.InducedConnections

/-! C01.02 of GEO-07-01. The statements use the intrinsic connection and
the actual smooth bundles of the P202 and smooth manifold interfaces. -/

set_option autoImplicit false

namespace Specs.Geo0701.C0102

universe u v w z t

/-- Relate the intrinsic tangent derivative to the connection on local sections. -/
def covOn_pointDerivativeType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.covOn_pointDerivativeType.{u,v,w}

/-- On global fields and sections this derivative is the original connection. -/
def pointDerivative_globalType : Prop :=
  P202Specs.Geometry.ConnectionForms.pointDerivative_globalType.{u,v,w}

/-- The entries of the connection matrix are smooth one-forms. -/
def connectionForm_smoothType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.connectionForm_smoothType.{u,v,w}

/-- The columns of the one-form matrix are the covariant derivatives of the frame. -/
def connectionForm_characterizationType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.connectionForm_characterizationType.{u,v,w}

/-- The coefficient identity for the covariant derivative in any local frame. -/
def local_frame_formulaType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.local_frame_formulaType.{u,v,w}

/-- The row-frame formula as an equality in the original fiber. -/
def local_frame_synthesisType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.local_frame_synthesisType.{u,v,w}

/-- The transition in the reverse direction is the inverse of the given transition. -/
def local_transition_inverseType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.local_transition_inverseType.{u,v,w}

/-- The connection matrix transforms by conjugation and the derivative of the transition. -/
def local_frame_transformationType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.local_frame_transformationType.{u,v,w}

/-- The actual pullback bundle has a unique connection differentiating pulled-back sections. -/
def canonical_pullback_exists_uniqueType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.canonical_pullback_exists_uniqueType.{u,v,w}

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.SectionExtensionData P202.ConnectionData

/-- Pulling back a smooth section along a smooth map gives a smooth section
of the canonical pullback bundle. -/
def pullbackSection_smoothType : Prop :=
  ∀ {n m r : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (F : N → M) (hF : IsSmoothMap T S F)
    (s : Section B),
    let P := P202.PullbackData.bundle B T F hF
    letI := P.space.topology
    SmoothSection P.space.bundle (fun q => s.val (F q))

/-- The frame formula uses a within derivative, which includes one-sided endpoints. -/
def curve_frame_formulaType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.curve_frame_formulaType.{u,v,w}

/-- A C¹ field along a C¹ segment has a unique derivative at each point of that segment. -/
def segment_derivativeType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.segment_derivativeType.{u,v,w}

/-- Differentiation along a curve agrees with the connection on restricted smooth sections. -/
def curve_derivative_sectionType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.curve_derivative_sectionType.{u,v,w}

/-- Under reparametrization the derivative scales by the within derivative of the parameter map. -/
def covariantDerivativeWithin_reparamType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.covariantDerivativeWithin_reparamType.{u,v,w}

/-- The bundle whose fibers are algebraic duals exists with the prescribed bundle coordinates. -/
def dual_bundle_existsType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_dualType.{u,v,w}

/-- The connection on the dual bundle satisfies the evaluation Leibniz rule. -/
def dual_exists_uniqueType : Prop :=
  P202Specs.Geometry.InducedConnections.dual_exists_uniqueType.{u,v,w}

/-- The bundle whose fibers are tensor products exists with the prescribed bundle coordinates. -/
def tensor_bundle_existsType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_tensorType.{u,v,w,z,t}

/-- The connection on a tensor bundle satisfies the pure tensor Leibniz rule. -/
def tensor_exists_uniqueType : Prop :=
  P202Specs.Geometry.InducedConnections.tensor_exists_uniqueType.{u,v,t,w,z}

/-- The pointwise tensor product of smooth sections is a smooth section of the actual tensor bundle. -/
def tensorSection_smoothType : Prop :=
  P202Specs.Geometry.InducedConnections.tensorSection_smoothType.{u,v,w,z,t}

/-- The tensor product derivative respects the balanced relation for smooth scalars. -/
def balanced_product_derivativeType : Prop :=
  P202Specs.Geometry.InducedConnections.balanced_product_derivativeType.{u,v,t,w,z}

/-- Evaluation contraction of a smooth section of the dual times primal tensor bundle is smooth. -/
def evaluation_contraction_smoothType : Prop :=
  P202Specs.Geometry.InducedConnections.evaluation_contraction_smoothType.{u,v,w}

/-- Evaluation contraction commutes with differentiation on arbitrary sections of the dual times primal tensor bundle. -/
def evaluation_contraction_derivativeType : Prop :=
  P202Specs.Geometry.InducedConnections.evaluation_contraction_derivativeType.{u,v,w}

/-- All finite mixed powers have induced connections commuting with every dual-primal slot contraction. -/
def mixed_calculus_existsType : Prop :=
  P202Specs.Geometry.InducedConnections.mixed_calculus_existsType.{u,v,w}

end Specs.Geo0701.C0102
