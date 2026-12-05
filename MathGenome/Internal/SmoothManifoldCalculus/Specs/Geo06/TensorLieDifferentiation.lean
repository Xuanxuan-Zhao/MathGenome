import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothMixedTensors
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FlowBracketDerivative
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch07.TensorLieDerivative

/-! GEO-06 C03.07, Lie differentiation on the intrinsic mixed tensor fibers. -/

set_option autoImplicit false

namespace Specs.Geo06.TensorLieDifferentiation

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData _root_.SmoothManifolds.TensorLieData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TensorData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily FlowSmoothAt)
open Specs.Geo06.MaximalIntegralCurves (IsIntegralCurveOnValue)
open Specs.Geo06.BoundaryTangentFlow (IsTangentToBoundary)
open Specs.Geo06.FlowBracketDerivative (asMathGenomeFamily)
open Set Filter
open scoped Topology
universe u

/-- The derivative in the fixed fiber at `p`. The transport used in this
test is mixed pullback by the actual differential of each time map germ. -/
abbrev HasFlowDerivative {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} (B : TangentBundleStructure S)
    (F : CurveFamily M) {r s : ℕ} (A Z : _root_.SmoothManifolds.TensorData.Field S r s) (p : M) : Prop :=
  HasTensorFlowDerivative B (asMathGenomeFamily F) A Z p

/-- A smooth two-sided flow near an initial point, with a common short time
interval on an open neighborhood of initial states. The integral curves
are those of `X`. The family may be defined on a larger time domain. -/
structure LocalFlowAt {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S}
    (X : SmoothField B) (F : CurveFamily M) (p : M) where
  time : D13Unified.OpenTimeInterval
  zero_mem : (0 : ℝ) ∈ time.carrier
  states : Set M
  states_open : IsOpen states
  point_mem : p ∈ states
  time_subset : ∀ q ∈ states, time.carrier ⊆ (F.interval q).carrier
  initial : ∀ q ∈ states, F.curve q 0 = q
  integral : ∀ q ∈ states, IsIntegralCurveOnValue X time.carrier (F.curve q)
  smooth : ∀ q ∈ states, ∀ t ∈ time.carrier, FlowSmoothAt S F (t, q)
  flow_law : ∀ q ∈ states, ∀ s ∈ time.carrier, ∀ t : ℝ, s + t ∈ time.carrier →
    F.curve (F.curve q s) t = F.curve q (s + t)

/-- The intrinsic smooth derivative, characterized in every chart by the
first-order mixed tensor formula. Arbitrary fields are allowed at boundary
points. The maximal-flow conclusion is for the shared GEO-06 family. -/
def tensor_constructionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B) (r s : ℕ) (A : SmoothTensor B r s),
    ∃! Z : SmoothTensor B r s, CoordinateLieDerivative B X A.val Z.val ∧
      (IsTangentToBoundary X → ∀ F : CurveFamily M, IsMaximalFamily X F →
        ∀ p, HasFlowDerivative B F A.val Z.val p)

/-- On a manifold with empty intrinsic boundary the maximal flow computes the
derivative, for either choice of ordinary atlas model. -/
def tensor_boundaryless_flowType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (X : SmoothField B) (r s : ℕ) (A Z : SmoothTensor B r s),
    CoordinateLieDerivative B X A.val Z.val →
    ∀ F : CurveFamily M, IsMaximalFamily X F →
      ∀ p, HasFlowDerivative B F A.val Z.val p

/-- Wherever a two-sided flow germ exists, it computes the same Lie derivative.
This includes interior points of arbitrary fields on manifolds with boundary. -/
def tensor_local_flowType : Prop :=
  ∀ {n r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B) (A Z : SmoothTensor B r s),
    CoordinateLieDerivative B X A.val Z.val →
    ∀ (F : CurveFamily M) (p : M), LocalFlowAt X F p →
      HasFlowDerivative B F A.val Z.val p

/-- Every interior point has such a local flow, with both the initial states
and the short trajectories in the intrinsic interior. -/
def interior_flow_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B) (p : M), p ∈ manifoldInterior S →
    ∃ (F : CurveFamily M) (L : LocalFlowAt X F p),
      L.states ⊆ manifoldInterior S ∧
      ∀ q ∈ L.states, ∀ t ∈ L.time.carrier, F.curve q t ∈ manifoldInterior S

/-- The local coordinate formulas are expressed in the same tensor fibers as
the smooth bundle, via the chart frame and its dual. -/
abbrev tensor_smooth_iffType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.tensor_smooth_iffType.{u}

abbrev scalar_tensorType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.scalar_tensorType.{u}

/-- The scalar inclusion used for Lie differentiation is the inverse of
the canonical scalar identification of the tensor unit. -/
def scalar_tensor_unitType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (f : M → ℝ) (p : M),
    Specs.Geo06.SmoothMixedTensors.scalarTensorValue (TangentSpace S p)
      (scalarTensorField (S := S) f p) = f p

abbrev vector_tensorType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.vector_tensorType.{u}

abbrev covariant_formulaType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.covariant_formulaType.{u}

abbrev tensor_linearityType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.tensor_linearityType.{u}

abbrev tensor_productType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.tensor_productType.{u}

abbrev tensor_contractionType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.tensor_contractionType.{u}

abbrev tensor_permutationType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.tensor_permutationType.{u}

abbrev boundary_extension_uniqueType :=
  Specs.SmoothManifolds.Ch07.TensorLieDerivative.boundary_extension_uniqueType.{u}

/-- Continuous agreement on the dense interior gives uniqueness of the
smooth extension on any open neighborhood, in the genuine tensor bundle. -/
def boundary_local_extension_uniqueType : Prop :=
  ∀ {n r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (T : TensorBundle S r s) (U : Set M), IsOpen U →
    ∀ (A Z : Field S r s),
    letI := (tensorSpace T).topology
    let sectionMap := fun (C : Field S r s) (p : M) =>
      (⟨p, C p⟩ : Bundle.TotalSpace (Euclidean (n^r*n^s))
        (fun q => Fiber (TangentSpace S q) r s))
    (∀ p ∈ U, ManifoldSmoothAt S.smoothStructure.val
      (tensorSpace T).bundle.totalManifold.smoothStructure.val (sectionMap A) p) →
    (∀ p ∈ U, ManifoldSmoothAt S.smoothStructure.val
      (tensorSpace T).bundle.totalManifold.smoothStructure.val (sectionMap Z) p) →
    (∀ p ∈ U ∩ manifoldInterior S, A p = Z p) → ∀ p ∈ U, A p = Z p

/-- Differentiating mixed pullback commutes with all permitted contractions. -/
def tensor_flow_contractionType : Prop :=
  ∀ {n r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S) (F : CurveFamily M)
    (i : Fin (r+1)) (j : Fin (s+1)) (A Z : Field S (r+1) (s+1)) (p : M),
    HasFlowDerivative B F A Z p →
    HasFlowDerivative B F
      (fun q => contract (TangentSpace S q) i j (A q))
      (fun q => contract (TangentSpace S q) i j (Z q)) p

/-- Differentiating mixed pullback commutes with permutations within either
variance. -/
def tensor_flow_permutationType : Prop :=
  ∀ {n r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S) (F : CurveFamily M)
    (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) (A Z : Field S r s) (p : M),
    HasFlowDerivative B F A Z p →
    HasFlowDerivative B F
      (fun q => mixedPermute (TangentSpace S q) r s σ τ (A q))
      (fun q => mixedPermute (TangentSpace S q) r s σ τ (Z q)) p

/-- Leibniz's formula for flow differentiation. The time-zero map is only
required to be the identity germ at the evaluation point. -/
def tensor_flow_productType : Prop :=
  ∀ {n r s r' s' : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S) (F : CurveFamily M)
    (A ZA : Field S r s) (C ZC : Field S r' s') (p : M),
    (fun q => F.curve q 0) =ᶠ[𝓝 p] id →
    HasFlowDerivative B F A ZA p → HasFlowDerivative B F C ZC p →
    HasFlowDerivative B F
      (fun q => tensorMultiply (TangentSpace S q) r s r' s' (A q) (C q))
      (fun q => tensorMultiply (TangentSpace S q) r s r' s' (ZA q) (C q) +
        tensorMultiply (TangentSpace S q) r s r' s' (A q) (ZC q)) p

end Specs.Geo06.TensorLieDifferentiation
