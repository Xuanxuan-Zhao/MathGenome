import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-! Covariant derivatives of bilinear forms in the convention of C02.13. -/

namespace Geo0701.PseudoCovariantForms.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open P202.Geometry.CurvatureAlgebra (fieldLift)
open LinearMap (BilinForm)
open Geo0701.PseudoMetricData.Specs (PseudoMetric metricTrace sharp schouten)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

abbrev FormFamily (S : SmoothManifold n .euclidean M) :=
  (p : M) → BilinForm ℝ (TangentSpace S p)

def IsSmooth (B : FormFamily S) : Prop :=
  ∀ Y Z : Field S, (fun p => B p (Y.val p) (Z.val p)) ∈
    SmoothManifolds.globalSmoothAlgebra S

abbrev ThreeForm (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] BilinForm ℝ V

/-- Smoothness of a fiberwise trilinear tensor is tested against smooth fields. -/
structure SmoothThreeForm (S : SmoothManifold n .euclidean M) where
  val : (p : M) → ThreeForm (TangentSpace S p)
  smooth : ∀ X Y Z : Field S, (fun p => val p (X.val p) (Y.val p) (Z.val p)) ∈
    SmoothManifolds.globalSmoothAlgebra S

noncomputable def eval (B : FormFamily S) (hB : IsSmooth B) (Y Z : Field S) :
    GlobalSmooth S :=
  ⟨fun p => B p (Y.val p) (Z.val p), hB Y Z⟩

noncomputable def fieldDerivative (C : Connection (tangentBundle S))
    (B : FormFamily S) (hB : IsSmooth B) (X Y Z : Field S) : GlobalSmooth S :=
  act S X (eval B hB Y Z) - eval B hB (C.cov X Y) Z - eval B hB Y (C.cov X Z)

/-- The first slot is the direction of differentiation. The descent theorem
identifies this reference value with the formula on every choice of fields. -/
noncomputable def derivative (C : Connection (tangentBundle S)) (B : FormFamily S)
    (p : M) (x y z : TangentSpace S p) : ℝ :=
  let X := fieldLift (S := S) p x
  let Y := fieldLift (S := S) p y
  let Z := fieldLift (S := S) p z
  scalarDerivative S (fun q => B q (Y.val q) (Z.val q)) p x -
    B p ((C.cov X Y).val p) z - B p y ((C.cov X Z).val p)

/-- Alternation in the differentiation direction and the first form slot. -/
noncomputable def exteriorDerivative (C : Connection (tangentBundle S)) (B : FormFamily S)
    (p : M) (x y z : TangentSpace S p) : ℝ :=
  derivative C B p x y z - derivative C B p y x z

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

/-- Contraction of slots one and two with the inverse metric, using a basis
and the metric duals of its coordinate covectors. -/
noncomputable def divergence (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (B : FormFamily S) (p : M) (z : TangentSpace S p) : ℝ :=
  letI : Module.Free ℝ (TangentSpace S p) := Module.Free.of_divisionRing ℝ (TangentSpace S p)
  let b := Module.finBasis ℝ (TangentSpace S p)
  ∑ i, derivative C B p (b i) (sharp g p (b.coord i)) z

/-- Cotton in slots (i,j,l), using the Schouten tensor in dimension at least three. -/
noncomputable def cotton (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) (x y z : TangentSpace S p) : ℝ :=
  exteriorDerivative C (schouten g C hn) p x y z

def derivative_applyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (B : FormFamily S) (hB : IsSmooth B)
    (X Y Z : Field S) (p : M),
    derivative C B p (X.val p) (Y.val p) (Z.val p) = (fieldDerivative C B hB X Y Z).val p

def derivative_tensorType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (B : FormFamily S), IsSmooth B →
    ∃! T : SmoothThreeForm S, ∀ p x y z, T.val p x y z = derivative C B p x y z

def exteriorDerivative_tensorType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (B : FormFamily S), IsSmooth B →
    ∃ T : SmoothThreeForm S, ∀ p x y z, T.val p x y z = exteriorDerivative C B p x y z

/-- Fix the last slot and keep the first two slots as a bilinear form. -/
def firstTwoSlice {V : Type u} [AddCommGroup V] [Module ℝ V] (T : ThreeForm V) (z : V) :
    BilinForm ℝ V where
  toFun x := (T x).flip z
  map_add' x y := LinearMap.ext fun w => by
    change T (x + y) w z = T x w z + T y w z
    simp only [map_add, LinearMap.add_apply]
  map_smul' a x := LinearMap.ext fun w => by
    change T (a • x) w z = a • T x w z
    simp only [map_smul, LinearMap.smul_apply]

def divergence_eq_traceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (B : FormFamily S)
    (p : M) (T : ThreeForm (TangentSpace S p)),
    (∀ x y z, T x y z = derivative C B p x y z) →
    ∀ z, divergence g C B p z = metricTrace g p (firstTwoSlice T z)

def derivative_addType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (B B' : FormFamily S),
    IsSmooth B → IsSmooth B' →
    ∀ p x y z, derivative C (B + B') p x y z =
      derivative C B p x y z + derivative C B' p x y z

def derivative_smulType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (B : FormFamily S) (a : ℝ), IsSmooth B →
    ∀ p x y z, derivative C (a • B) p x y z = a * derivative C B p x y z

def derivative_mulType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (B : FormFamily S) (f : GlobalSmooth S), IsSmooth B →
    ∀ p x y z, derivative C (fun q => f.val q • B q) p x y z =
      scalarDerivative S f.val p x * B p y z + f.val p * derivative C B p x y z

abbrev FormFamilyType := type_of% (@FormFamily)
abbrev IsSmoothType := type_of% (@IsSmooth)
abbrev SmoothThreeFormType := type_of% (@SmoothThreeForm)
abbrev SmoothThreeFormValue : SmoothThreeFormType := @SmoothThreeForm
abbrev fieldDerivativeType := type_of% (@fieldDerivative)
abbrev derivativeType := type_of% (@derivative)
abbrev exteriorDerivativeType := type_of% (@exteriorDerivative)
abbrev divergenceType := type_of% (@divergence)
abbrev cottonType := type_of% (@cotton)

end Geo0701.PseudoCovariantForms.Specs
