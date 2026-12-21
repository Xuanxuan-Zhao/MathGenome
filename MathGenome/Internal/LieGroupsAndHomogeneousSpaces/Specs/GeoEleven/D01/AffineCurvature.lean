import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineFrames

open Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.FrameData SmoothManifolds.MapData SmoothManifolds.BundleData
open P202.ConnectionData P202.CurvatureData P202.TorsionMetricData

namespace Specs.GeoEleven.AffineCurvature

local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "differential" => SmoothManifolds.differential

noncomputable section

universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}

def torsionTensorType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : Connection (tangentBundle S)),
    ∃! T : TangentTwoTensor S, ∀ (X Y : Field S) (p : M),
      T.val p (X.val p) (Y.val p) = (torsion C X Y).val p

def curvatureTensorType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : Connection (tangentBundle S)),
    ∃! R : CurvatureTensor S, RepresentsCurvature C R

/-- The scalar entries of a tangent frame's coframe. -/
def coframe {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
    (i : Fin n) (p : U) : TS S p.val →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (b.basis p).equivFun.toLinearMap

/-- The invariant evaluation formula for the exterior derivative of a local scalar
one-form. Its arguments are global test fields, while only their germs matter. -/
def exteriorOnFields {U : Set M} (α : ∀ p : U, TS S p.val →ₗ[ℝ] ℝ)
    (X Y : Field S) (p : U) : ℝ :=
  scalarDerivative S (totalize fun q : U => α q (Y.val q.val)) p.val (X.val p.val) -
  scalarDerivative S (totalize fun q : U => α q (X.val q.val)) p.val (Y.val p.val) -
  α p ((bracket X Y).val p.val)

/-- The torsion structure equation in every smooth local frame. -/
def torsionFrameType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : Connection (tangentBundle S)) (T : TangentTwoTensor S),
    (∀ (X Y : Field S) (p : M),
      T.val p (X.val p) (Y.val p) = (torsion C X Y).val p) →
    ∀ {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
      (X Y : Field S) (p : U) (i : Fin n),
      coframe b i p (T.val p.val (X.val p.val) (Y.val p.val)) =
        exteriorOnFields (coframe b i) X Y p +
          (∑ j, connectionForm C b p i j (X.val p.val) * coframe b j p (Y.val p.val)) -
          (∑ j, connectionForm C b p i j (Y.val p.val) * coframe b j p (X.val p.val))

/-- The curvature structure equation in every smooth local frame.
Evaluation on frame columns gives the full matrix of the endomorphism. -/
def curvatureFrameType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : Connection (tangentBundle S)) (R : CurvatureTensor S),
    RepresentsCurvature C R →
    ∀ {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
      (X Y : Field S) (p : U) (i j : Fin n),
      coframe b i p (R.val p.val (X.val p.val) (Y.val p.val) (b.section_ j p)) =
        exteriorOnFields (fun q => connectionForm C b q i j) X Y p +
          (∑ k, connectionForm C b p i k (X.val p.val) * connectionForm C b p k j (Y.val p.val)) -
          (∑ k, connectionForm C b p i k (Y.val p.val) * connectionForm C b p k j (X.val p.val))

variable {m : ℕ} {c : ModelKind} {N : Type u} [TopologicalSpace N]
    {Q : SmoothManifold m c N}

/-- Pullback of a scalar one-form on an open frame domain by the actual
differential. The domain of the result is the inverse image of that open set. -/
def pullbackOne {U : Set M} {f : N → M} (hf : IsSmoothMap Q S f)
    (α : ∀ p : U, TS S p.val →ₗ[ℝ] ℝ) (q : f ⁻¹' U) : TS Q q.val →ₗ[ℝ] ℝ :=
  (α ⟨f q.val, q.property⟩).comp (differential Q S f hf q.val)

/-- The torsion equation after pulling back both the coframe and the connection forms. -/
def torsionPullbackType : Prop :=
  ∀ {n m : ℕ} {a c : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {Q : SmoothManifold m c N}
    (C : Connection (tangentBundle S)) (T : TangentTwoTensor S),
    (∀ (X Y : Field S) (p : M),
      T.val p (X.val p) (Y.val p) = (torsion C X Y).val p) →
    ∀ {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
      {f : N → M} (hf : IsSmoothMap Q S f) (X Y : Field Q) (q : f ⁻¹' U) (i : Fin n),
      let p : U := ⟨f q.val, q.property⟩
      let u := differential Q S f hf q.val (X.val q.val)
      let v := differential Q S f hf q.val (Y.val q.val)
      coframe b i p (T.val p.val u v) =
        exteriorOnFields (pullbackOne hf (coframe b i)) X Y q +
          (∑ j, connectionForm C b p i j u * coframe b j p v) -
          (∑ j, connectionForm C b p i j v * coframe b j p u)

/-- The curvature equation after pulling back the connection forms; no condition on the
map's rank or on the connection's torsion is imposed. -/
def curvaturePullbackType : Prop :=
  ∀ {n m : ℕ} {a c : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {Q : SmoothManifold m c N}
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S),
    RepresentsCurvature C R →
    ∀ {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
      {f : N → M} (hf : IsSmoothMap Q S f) (X Y : Field Q) (q : f ⁻¹' U) (i j : Fin n),
      let p : U := ⟨f q.val, q.property⟩
      let u := differential Q S f hf q.val (X.val q.val)
      let v := differential Q S f hf q.val (Y.val q.val)
      coframe b i p (R.val p.val u v (b.section_ j p)) =
        exteriorOnFields (pullbackOne hf (fun z => connectionForm C b z i j)) X Y q +
          (∑ k, connectionForm C b p i k u * connectionForm C b p k j v) -
          (∑ k, connectionForm C b p i k v * connectionForm C b p k j u)

end

end Specs.GeoEleven.AffineCurvature
