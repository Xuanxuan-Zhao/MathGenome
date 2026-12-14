import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoCurvatureDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoCurvature
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SecondBianchi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The derivative of covariant curvature for arbitrary metric signature. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.PseudoCurvatureDerivative

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.SecondBianchiData
open P202.Geometry
open ConnectionForms (section_add_apply section_smul_apply section_zero_apply
  scalarDerivative_global section_evaluation_surjective)
open CurvatureAlgebra (fieldLift fieldLift_value)
open Geo0701.PseudoMetricData.Specs

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

noncomputable abbrev curvatureDerivative := @Specs.curvatureDerivative

@[simp] theorem curvatureDerivative_apply (g : PseudoMetric S)
    (C : Connection (tangentBundle S)) (p : M) (d x y z t : TangentSpace S p) :
    curvatureDerivative g C p d ![x, y, z, t] =
      g.form p (covariantDerivative C (curvatureTensor C) p d x y t) z :=
  rfl

theorem curvatureDerivative_rule : Specs.curvatureDerivative_ruleType.{u} := by
  intro n M inst S g C hC D X Y Z T p
  rw [curvatureDerivative_apply, (SecondBianchi.derivative_rule C (curvatureTensor C) p).1 D X Y T]
  have h := hC.2 D (tensorSection (curvatureTensor C) X Y T) Z p
  change scalarDerivative S (fun q =>
      curvatureForm g C q ![X.val q, Y.val q, Z.val q, T.val q]) p (D.val p) =
      g.form p ((C.cov D (tensorSection (curvatureTensor C) X Y T)).val p) (Z.val p) +
        curvatureForm g C p ![X.val p, Y.val p, (C.cov D Z).val p, T.val p] at h
  rw [h]
  simp only [tensorDerivativeField, section_add_apply, section_smul_apply,
    SecondBianchi.tensorSection_apply, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.smul_left, neg_one_mul]
  change g.form p ((C.cov D (tensorSection (curvatureTensor C) X Y T)).val p) (Z.val p) -
      curvatureForm g C p ![(C.cov D X).val p, Y.val p, Z.val p, T.val p] -
      curvatureForm g C p ![X.val p, (C.cov D Y).val p, Z.val p, T.val p] -
      curvatureForm g C p ![X.val p, Y.val p, Z.val p, (C.cov D T).val p] = _
  ring

theorem curvatureDerivative_smooth : Specs.curvatureDerivative_smoothType.{u} := by
  intro n M inst S g C D X Y Z T
  let U : Field S := ⟨_, SecondBianchi.derivative_smooth C (curvatureTensor C) D X Y T⟩
  exact PseudoDuality.pairing_smooth g U Z

theorem curvatureDerivative_second_bianchi :
    Specs.curvatureDerivative_second_bianchiType.{u} := by
  intro n M inst S g C hC p d x y z t
  obtain ⟨D, rfl⟩ := section_evaluation_surjective (tangentBundle S) p d
  obtain ⟨X, rfl⟩ := section_evaluation_surjective (tangentBundle S) p x
  obtain ⟨Y, rfl⟩ := section_evaluation_surjective (tangentBundle S) p y
  obtain ⟨T, rfl⟩ := section_evaluation_surjective (tangentBundle S) p t
  have h := congrArg (fun V : Field S => g.form p (V.val p) z)
    (SecondBianchi.field_second_bianchi C hC.1 (curvatureTensor C)
      (CurvatureAlgebra.curvatureFiber_apply C) D X Y T)
  rw [curvatureDerivative_apply, curvatureDerivative_apply, curvatureDerivative_apply]
  have rule := (SecondBianchi.derivative_rule C (curvatureTensor C) p).1
  rw [rule D X Y T, rule X Y D T, rule Y D X T]
  simpa only [section_add_apply, section_zero_apply, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.zero_left] using h

theorem curvatureDerivative_algebraic : Specs.curvatureDerivative_algebraicType.{u} := by
  intro n M inst S g C hC p d
  let D := fieldLift p d
  let F (X Y Z T : Field S) : GlobalSmooth S :=
    ⟨_, PseudoCurvature.curvatureForm_smooth g C X Y Z T⟩
  let A (X Y Z T : Field S) : ℝ := (F X Y Z T).val p
  let B (X Y Z T : Field S) : ℝ := (act S D (F X Y Z T)).val p
  let L (X Y Z T : Field S) : ℝ :=
    curvatureDerivative g C p d ![X.val p, Y.val p, Z.val p, T.val p]
  have rule (X Y Z T : Field S) : L X Y Z T =
      B X Y Z T - A (C.cov D X) Y Z T - A X (C.cov D Y) Z T -
        A X Y (C.cov D Z) T - A X Y Z (C.cov D T) := by
    have h := curvatureDerivative_rule g C hC D X Y Z T p
    rw [scalarDerivative_global (F X Y Z T) D p] at h
    simpa only [L, D, fieldLift_value] using h
  have alg := PseudoCurvature.curvatureForm_algebraic g C hC
  have skewFirst (X Y Z T : Field S) : F Y X Z T = -F X Y Z T :=
    Subtype.ext (funext fun q => (alg q).1 (X.val q) (Y.val q) (Z.val q) (T.val q))
  have skewLast (X Y Z T : Field S) : F X Y T Z = -F X Y Z T :=
    Subtype.ext (funext fun q => (alg q).2.1 (X.val q) (Y.val q) (Z.val q) (T.val q))
  have exchange (X Y Z T : Field S) : F Z T X Y = F X Y Z T :=
    Subtype.ext (funext fun q => (alg q).2.2.1 (X.val q) (Y.val q) (Z.val q) (T.val q))
  have cyclic (X Y Z T : Field S) : F X Y Z T + F Y Z X T + F Z X Y T = 0 :=
    Subtype.ext (funext fun q => (alg q).2.2.2 (X.val q) (Y.val q) (Z.val q) (T.val q))
  let ev (f : GlobalSmooth S) : ℝ := f.val p
  let dev (f : GlobalSmooth S) : ℝ := (act S D f).val p
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro x y z t
    obtain ⟨X, rfl⟩ := section_evaluation_surjective (tangentBundle S) p x
    obtain ⟨Y, rfl⟩ := section_evaluation_surjective (tangentBundle S) p y
    obtain ⟨Z, rfl⟩ := section_evaluation_surjective (tangentBundle S) p z
    obtain ⟨T, rfl⟩ := section_evaluation_surjective (tangentBundle S) p t
  · change L Y X Z T = -L X Y Z T
    have h₀ : B Y X Z T = -B X Y Z T := by
      simpa only [dev, map_neg, Subalgebra.coe_neg, Pi.neg_apply] using
        congrArg dev (skewFirst X Y Z T)
    have h₁ : A Y (C.cov D X) Z T = -A (C.cov D X) Y Z T :=
      congrArg ev (skewFirst (C.cov D X) Y Z T)
    have h₂ : A (C.cov D Y) X Z T = -A X (C.cov D Y) Z T :=
      congrArg ev (skewFirst X (C.cov D Y) Z T)
    have h₃ : A Y X (C.cov D Z) T = -A X Y (C.cov D Z) T :=
      congrArg ev (skewFirst X Y (C.cov D Z) T)
    have h₄ : A Y X Z (C.cov D T) = -A X Y Z (C.cov D T) :=
      congrArg ev (skewFirst X Y Z (C.cov D T))
    rw [rule, rule, h₀, h₁, h₂, h₃, h₄]
    ring
  · change L X Y T Z = -L X Y Z T
    have h₀ : B X Y T Z = -B X Y Z T := by
      simpa only [dev, map_neg, Subalgebra.coe_neg, Pi.neg_apply] using
        congrArg dev (skewLast X Y Z T)
    have h₁ : A (C.cov D X) Y T Z = -A (C.cov D X) Y Z T :=
      congrArg ev (skewLast (C.cov D X) Y Z T)
    have h₂ : A X (C.cov D Y) T Z = -A X (C.cov D Y) Z T :=
      congrArg ev (skewLast X (C.cov D Y) Z T)
    have h₃ : A X Y T (C.cov D Z) = -A X Y (C.cov D Z) T :=
      congrArg ev (skewLast X Y (C.cov D Z) T)
    have h₄ : A X Y (C.cov D T) Z = -A X Y Z (C.cov D T) :=
      congrArg ev (skewLast X Y Z (C.cov D T))
    rw [rule, rule, h₀, h₁, h₂, h₃, h₄]
    ring
  · change L Z T X Y = L X Y Z T
    have h₀ : B Z T X Y = B X Y Z T := congrArg dev (exchange X Y Z T)
    have h₁ : A Z T (C.cov D X) Y = A (C.cov D X) Y Z T :=
      congrArg ev (exchange (C.cov D X) Y Z T)
    have h₂ : A Z T X (C.cov D Y) = A X (C.cov D Y) Z T :=
      congrArg ev (exchange X (C.cov D Y) Z T)
    have h₃ : A (C.cov D Z) T X Y = A X Y (C.cov D Z) T :=
      congrArg ev (exchange X Y (C.cov D Z) T)
    have h₄ : A Z (C.cov D T) X Y = A X Y Z (C.cov D T) :=
      congrArg ev (exchange X Y Z (C.cov D T))
    rw [rule, rule, h₀, h₁, h₂, h₃, h₄]
    ring
  · change L X Y Z T + L Y Z X T + L Z X Y T = 0
    have h₀ : B X Y Z T + B Y Z X T + B Z X Y T = 0 := by
      simpa only [dev, map_add, map_zero, Subalgebra.coe_add, Subalgebra.coe_zero,
        Pi.add_apply, Pi.zero_apply] using congrArg dev (cyclic X Y Z T)
    have hA (U V W H : Field S) : A U V W H + A V W U H + A W U V H = 0 :=
      congrArg ev (cyclic U V W H)
    rw [rule, rule, rule]
    linarith only [h₀, hA (C.cov D X) Y Z T, hA X (C.cov D Y) Z T,
      hA X Y (C.cov D Z) T, hA X Y Z (C.cov D T)]

end Geo0701.PseudoCurvatureDerivative
