import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConformalMetric
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoLeviCivita
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoScalarCalculus

/-! The difference tensor of the two Levi–Civita connections in C02.13. -/

namespace Geo0701.ConformalConnection.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.SectionExtensionData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The conformal connection difference as a bilinear map on each tangent fiber. -/
noncomputable def differenceTensor (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) :
    TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
  let L : (TangentSpace S p →ₗ[ℝ] ℝ) →ₗ[ℝ]
      TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
    LinearMap.smulRightₗ
  let b := (L (differential f p)).flip
  b + b.flip + (-1 : ℝ) • (L.flip (gradient g f p)).comp (g.form p)

abbrev differenceTensorType := type_of% (@differenceTensor.{u})

def differenceTensor_applyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) (x y : TangentSpace S p),
    differenceTensor g f p x y =
      differential f p x • y + differential f p y • x - g.form p x y • gradient g f p

/-- Smoothness of the bilinear tensor, tested on smooth tangent fields. -/
def differenceTensor_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (X Y : Field S),
    SmoothSection (tangentBundle S) (fun p => differenceTensor g f p (X.val p) (Y.val p))

/-- The two connections differ by the same tensor for all smooth vector fields. -/
def cov_subType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S)),
    IsLeviCivita g C → IsLeviCivita (ConformalMetric.Specs.rescale g f) Ĉ →
    ∀ (X Y : Field S) (p : M),
      (Ĉ.cov X Y).val p - (C.cov X Y).val p =
        differenceTensor g f p (X.val p) (Y.val p)

end Geo0701.ConformalConnection.Specs
