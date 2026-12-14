import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SecondBianchi

/-! The covariant derivative of curvature in the index order of C02.13. -/

namespace Geo0701.PseudoCurvatureDerivative.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.SecondBianchiData
open Geo0701.PseudoMetricData.Specs
open Geo0701.MetricTensorAlgebra.Specs (CovariantFour IsAlgebraicCurvature)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- Lower the output index of the derivative of the curvature operator,
using the order `g((∇_d R)(x,y)t,z)`. -/
noncomputable def curvatureDerivative (g : PseudoMetric S)
    (C : Connection (tangentBundle S)) (p : M) :
    TangentSpace S p →ₗ[ℝ] CovariantFour (TangentSpace S p) where
  toFun d := MultilinearMap.mk'
    (fun v => g.form p (covariantDerivative C (curvatureTensor C) p d (v 0) (v 1) (v 3)) (v 2))
    (by
      intro v i x y
      fin_cases i <;> simp [Function.update, LinearMap.add_apply, map_add])
    (by
      intro v i a x
      fin_cases i <;> simp [Function.update, LinearMap.smul_apply, map_smul])
  map_add' d e := by
    apply MultilinearMap.ext
    intro v
    change g.form p (covariantDerivative C (curvatureTensor C) p (d + e)
      (v 0) (v 1) (v 3)) (v 2) = _
    simp only [map_add, LinearMap.add_apply, add_apply, MultilinearMap.mk'_apply]
  map_smul' a d := by
    apply MultilinearMap.ext
    intro v
    change g.form p (covariantDerivative C (curvatureTensor C) p (a • d)
      (v 0) (v 1) (v 3)) (v 2) = _
    simp only [map_smul, LinearMap.smul_apply, smul_apply, MultilinearMap.mk'_apply,
      RingHom.id_apply]

abbrev curvatureDerivativeType := type_of% (@curvatureDerivative)

def curvatureDerivative_applyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (p : M)
    (d x y z t : TangentSpace S p),
    curvatureDerivative g C p d ![x, y, z, t] =
      g.form p (covariantDerivative C (curvatureTensor C) p d x y t) z

/-- The scalar evaluation rule for the induced covariant derivative. -/
def curvatureDerivative_ruleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (D X Y Z T : Field S) (p : M),
      curvatureDerivative g C p (D.val p) ![X.val p, Y.val p, Z.val p, T.val p] =
        scalarDerivative S (fun q => curvatureForm g C q ![X.val q, Y.val q, Z.val q, T.val q])
          p (D.val p) -
        curvatureForm g C p ![(C.cov D X).val p, Y.val p, Z.val p, T.val p] -
        curvatureForm g C p ![X.val p, (C.cov D Y).val p, Z.val p, T.val p] -
        curvatureForm g C p ![X.val p, Y.val p, (C.cov D Z).val p, T.val p] -
        curvatureForm g C p ![X.val p, Y.val p, Z.val p, (C.cov D T).val p]

/-- Smoothness of the covariant derivative under evaluation on smooth fields. -/
def curvatureDerivative_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (D X Y Z T : Field S),
    (fun p => curvatureDerivative g C p (D.val p) ![X.val p, Y.val p, Z.val p, T.val p]) ∈
      SmoothManifolds.globalSmoothAlgebra S

/-- For each derivative direction the four curvature slots retain all algebraic symmetries. -/
def curvatureDerivative_algebraicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (p : M) (d : TangentSpace S p), IsAlgebraicCurvature (curvatureDerivative g C p d)

/-- The second Bianchi identity in the derivative direction and the first two curvature slots. -/
def curvatureDerivative_second_bianchiType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (p : M) (d x y z t : TangentSpace S p),
      curvatureDerivative g C p d ![x, y, z, t] +
        curvatureDerivative g C p x ![y, d, z, t] +
        curvatureDerivative g C p y ![d, x, z, t] = 0

end Geo0701.PseudoCurvatureDerivative.Specs
