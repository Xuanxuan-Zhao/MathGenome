import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CotangentBundles
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentFunctor
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleRealization
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.Tensors

/-! C03.07 through the pullback operations. These contracts use the common
algebraic tensor fibers over the germ tangent spaces and the induced smooth
bundle charts. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Specs.Geo06.SmoothMixedTensors

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.TensorData
  _root_.SmoothManifolds.BundleOperationsData
open scoped TensorProduct

universe u v w z t q

def fiber_interpretationType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.fiber_interpretationType.{u}

def pure_evaluationType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.pure_evaluationType.{u}

def averaging_projectionsType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.averaging_projectionsType.{u}

def exists_powerBundleType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.exists_powerBundleType.{u}

def exists_tensorBundleType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.exists_tensorBundleType.{u}

def contraction_evaluationType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.contraction_evaluationType.{u}

def tensor_product_evaluationType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.tensor_product_evaluationType.{u}

def mixed_transport_naturalityType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.mixed_transport_naturalityType.{u}

def local_diffeomorphism_differentialType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.local_diffeomorphism_differentialType.{u}

def power_operations_smoothType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.power_operations_smoothType.{u}

def exists_tensorPullbackBundleType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.exists_tensorPullbackBundleType.{u}

def tensor_lift_smoothType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.tensor_operation_smoothType.{u,v,w,z,t,q}

def contraction_smoothType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.contraction_smoothType.{u}

def tensorMultiply_lift_smoothType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.tensor_multiplication_smoothType.{u,v}

def mixed_pullback_smoothType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.mixed_pullback_smoothType.{u}

def mixed_operations_smoothType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.mixed_operations_smoothType.{u}

def mixed_pullback_existsType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.mixed_pullback_existsType.{u}

def evaluate_covariantEquivType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.covariant_tensor_evaluationType.{u}

def covariantEquiv_mixedTransportType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.covariant_mixed_transportType.{u,v}

def isLocalDiffeomorphism_idType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.local_diffeomorphism_idType.{u}

def isLocalDiffeomorphism_compType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.local_diffeomorphism_compType.{u}

def covariantTensorPullback_smoothType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.covariant_tensor_pullback_smoothType.{u}

def covariantTensorPullback_applyType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.covariant_tensor_pullback_applyType.{u}

def covariantTensorPullback_idType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.covariant_tensor_pullback_idType.{u}

def covariantTensorPullback_compType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.covariant_tensor_pullback_compType.{u}

def covariantTensorPullback_mixedType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.covariant_tensor_pullback_mixedType.{u}

def covariantTensorPullback_existsType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.covariant_tensor_pullback_existsType.{u}

def mixed_pullback_idType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.mixed_pullback_idType.{u}

def mixed_pullback_compType : Prop :=
  _root_.Specs.SmoothManifolds.Ch05.Tensors.mixed_pullback_compType.{u}

/-- With both slot lists empty the tensor unit is the real scalar line. -/
def scalarTensorType :=
  ∀ (V : Type u) [AddCommMonoid V] [Module ℝ V], Fiber V 0 0 ≃ₗ[ℝ] ℝ

noncomputable def scalarTensorValue : scalarTensorType.{u} :=
  fun V _ _ => (covariantEquiv V 0).trans
    (PiTensorProduct.isEmptyEquiv (R := ℝ)
      (s := fun _ : Fin 0 => Module.Dual ℝ V) (Fin 0))

/-- Tensor coordinates use the ordered tuples in the tangent frame and the
dual frame. -/
def mixedCoordinatesType :=
  ∀ {V : Type u} [AddCommMonoid V] [Module ℝ V] {n : ℕ},
    (V ≃ₗ[ℝ] Euclidean n) → ∀ r s : ℕ, Fiber V r s ≃ₗ[ℝ] Euclidean (n^r*n^s)

noncomputable def mixedCoordinatesValue : mixedCoordinatesType.{u} :=
  fun {_} _ _ {n} e r s =>
    let d := e.symm.dualMap.trans (Pi.basisFun ℝ (Fin n)).dualBasis.equivFun
    (TensorProduct.congr (powerCoordinates e r) (powerCoordinates d s)).trans
      ((((Pi.basisFun ℝ (Fin (n^r))).tensorProduct
        (Pi.basisFun ℝ (Fin (n^s)))).reindex finProdFinEquiv).equivFun)

/-- The diagonal tensor trivializations are on the original chart domains
and use that chart's tangent and dual frames. -/
def tensorChartType : Prop :=
  ∀ {n r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (B : TensorBundle S r s) (c : TangentIndex S),
    letI := (tensorSpace B).topology
    (tensorSpace B).bundle.baseSet (c,c) = c.val.source ∧
    ∀ (p : M) (hp : p ∈ c.val.source) (x : Fiber (TangentSpace S p) r s),
      (((tensorSpace B).bundle.trivialization (c,c)) ⟨p,x⟩).2 =
        mixedCoordinatesValue (B.cotangent.tangent.fiberCoordinates.equiv c.val c.property p hp) r s x

/-- In tensor coordinates the chart transition is the tensor power of the
tangent transition on the upper factors and of its inverse dual on the
lower factors. The identity frame converts the model tensor to its array. -/
def tensorTransitionType : Prop :=
  ∀ {n r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (B : TensorBundle S r s)
    (c d : TangentIndex S) (p : M) (hc : p ∈ c.val.source) (hd : p ∈ d.val.source)
    (x : Fiber (TangentSpace S p) r s),
    letI := (tensorSpace B).topology
    let e := B.cotangent.tangent.fiberCoordinates.equiv c.val c.property p hc
    let g := B.cotangent.tangent.fiberCoordinates.equiv d.val d.property p hd
    let A := e.symm.trans g
    let K := mixedCoordinatesValue (LinearEquiv.refl ℝ (Euclidean n)) r s
    let Φ := TensorProduct.map (PiTensorProduct.map (fun _ : Fin r => A.toLinearMap))
      (PiTensorProduct.map (fun _ : Fin s => A.symm.toLinearMap.dualMap))
    (((tensorSpace B).bundle.trivialization (d,d)) ⟨p,x⟩).2 =
      K (Φ (K.symm (((tensorSpace B).bundle.trivialization (c,c)) ⟨p,x⟩).2))

/-- Every linear differential preserves tensor multiplication under covariant
pullback, including noninvertible differentials and tensors of degree zero. -/
def covariantTransport_mulType : Prop :=
  ∀ {V W : Type u} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (s t : ℕ) (A : Fiber W 0 s) (B : Fiber W 0 t),
    let pull := fun (k : ℕ) (C : Fiber W 0 k) =>
      (covariantEquiv V k).symm (covariantTransport k L (covariantEquiv W k C))
    pull (s+t) (tensorMultiply W 0 s 0 t A B) =
      tensorMultiply V 0 s 0 t (pull s A) (pull t B)

end Specs.Geo06.SmoothMixedTensors
