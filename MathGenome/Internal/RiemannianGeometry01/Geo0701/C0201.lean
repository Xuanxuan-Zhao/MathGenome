import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0201
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureTensorCommutators

set_option autoImplicit false

namespace Geo0701.C0201

open P202.CurvatureData P202.MetricData
open SmoothManifolds.TangentData
open P202.Geometry

universe u v w

theorem curvature_and_commutators : Specs.Geo0701.C0201.curvatureAndCommutatorsType.{u} := by
  obtain ⟨hTensorial, hExists, hSymmetries, hFirst, hSecond, hDual, hMixed, _,
    hInduced, _⟩ := CurvatureTensorCommutators.complete_curvature.{u}
  refine ⟨hTensorial, hExists, ?_, hSymmetries, hFirst, SecondBianchi.derivative_rule,
    hSecond, hDual, hMixed, hInduced⟩
  intro n a M _ S R i j k l p hp
  exact CurvatureAlgebra.tensor_coordinates_smooth R i j k l p hp

theorem dual_commutator_evaluation :
    Specs.Geo0701.C0201.dualCommutatorEvaluationType.{u, v, w} := by
  intro n r a M _ S ι E _ _ _ B C D
  exact CurvatureTensorCommutators.dual_commutator_evaluation B C D

theorem radial_curvature_self_adjoint : Specs.Geo0701.C0201.radialCurvatureSelfAdjointType.{u} := by
  intro n a M _ S g C hC R hR p T _ N
  have symmetries := curvature_and_commutators.{u}.2.2.2.1 g C hC R hR p
  let eval := LinearMap.applyₗ (R := ℝ) (M₂ := TangentSpace S p) T
  let evalEnd := LinearMap.applyₗ (R := ℝ)
    (M₂ := TangentSpace S p →ₗ[ℝ] TangentSpace S p) T
  let A : TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
    eval.comp (evalEnd.comp (R.val p))
  have preserves : ∀ V ∈ N, A V ∈ N := by
    intro V _
    change curvatureForm g R p V T T T = 0
    exact CharZero.neg_eq_self_iff.mp (symmetries V T T T).2.1.symm
  refine ⟨A.restrict preserves, fun _ => rfl, ?_⟩
  intro V W
  change curvatureForm g R p V T T W = pairing g p V (R.val p W T T)
  calc
    curvatureForm g R p V T T W = curvatureForm g R p T W V T :=
      (symmetries V T T W).2.2
    _ = -curvatureForm g R p W T V T := (symmetries T W V T).1
    _ = curvatureForm g R p W T T V := by rw [(symmetries W T V T).2.1, neg_neg]
    _ = pairing g p V (R.val p W T T) := g.symmetric p _ _

end Geo0701.C0201
