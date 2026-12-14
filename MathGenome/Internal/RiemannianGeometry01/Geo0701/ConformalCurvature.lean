import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConformalCurvature
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConformalConnection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Geo0701.ConformalCurvature

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData
open P202.TorsionMetricData (bracket)
open P202.Geometry
open P202.Geometry.ConnectionForms (section_add_apply section_smul_apply mulSection_apply scalarDerivative_global
  pointDerivative_global section_evaluation_surjective)
open Geo0701.PseudoMetricData.Specs
open Geo0701.ConformalMetric.Specs (rescale)
open Geo0701.MetricTensorAlgebra.Specs (kulkarniNomizu)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private noncomputable def pairing (g : PseudoMetric S) (Y T : Field S) : GlobalSmooth S :=
  ⟨fun p => g.form p (Y.val p) (T.val p), PseudoDuality.pairing_smooth g Y T⟩

private noncomputable def grad (g : PseudoMetric S) (f : GlobalSmooth S) : Field S :=
  ⟨gradient g f, PseudoScalarCalculus.gradient_smooth g f⟩

private noncomputable def correction (g : PseudoMetric S) (f : GlobalSmooth S)
    (Y T : Field S) : Field S :=
  mulSection (act S Y f) T + mulSection (act S T f) Y +
    (-1 : ℝ) • mulSection (pairing g Y T) (grad g f)

private theorem correction_value (g : PseudoMetric S) (f : GlobalSmooth S)
    (Y T : Field S) (p : M) :
    (correction g f Y T).val p =
      differential f p (Y.val p) • T.val p + differential f p (T.val p) • Y.val p -
        g.form p (Y.val p) (T.val p) • gradient g f p := by
  rw [PseudoMetricData.differential_apply_field, PseudoMetricData.differential_apply_field]
  rw [LeviCivita.tangent_sub_as_add]
  rfl

private theorem correction_tensor (g : PseudoMetric S) (f : GlobalSmooth S)
    (Y T : Field S) (p : M) :
    (correction g f Y T).val p =
      ConformalConnection.Specs.differenceTensor g f p (Y.val p) (T.val p) := by
  rw [ConformalConnection.differenceTensor_apply, correction_value]

private theorem correction_add_right (g : PseudoMetric S) (f : GlobalSmooth S)
    (X Y T : Field S) :
    correction g f X (Y + T) = correction g f X Y + correction g f X T := by
  apply Subtype.ext
  funext p
  simp only [correction_tensor, section_add_apply, map_add]

private theorem correction_sub_left (g : PseudoMetric S) (f : GlobalSmooth S)
    (X Y T : Field S) :
    correction g f (X + (-1 : ℝ) • Y) T =
      correction g f X T + (-1 : ℝ) • correction g f Y T := by
  apply Subtype.ext
  funext p
  simp only [correction_tensor, section_add_apply, section_smul_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply]

private theorem rescale_cov (g : PseudoMetric S) (f : GlobalSmooth S)
    (C Ĉ : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hĈ : IsLeviCivita (rescale g f) Ĉ) (X Y : Field S) :
    Ĉ.cov X Y = C.cov X Y + correction g f X Y := by
  apply Subtype.ext
  funext p
  rw [section_add_apply, correction_tensor]
  exact (sub_eq_iff_eq_add.mp (ConformalConnection.cov_sub g f C Ĉ hC hĈ X Y p)).trans
    (add_comm _ _)

private noncomputable def covCorrection (g : PseudoMetric S) (f : GlobalSmooth S)
    (C : Connection (tangentBundle S)) (X Y T : Field S) : Field S :=
  C.cov X (correction g f Y T) + (-1 : ℝ) • correction g f (C.cov X Y) T +
    (-1 : ℝ) • correction g f Y (C.cov X T)

private theorem curvature_change (g : PseudoMetric S) (f : GlobalSmooth S)
    (C Ĉ : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hĈ : IsLeviCivita (rescale g f) Ĉ) (X Y T : Field S) :
    curvature Ĉ X Y T = curvature C X Y T +
      (covCorrection g f C X Y T + (-1 : ℝ) • covCorrection g f C Y X T) +
      (correction g f X (correction g f Y T) +
        (-1 : ℝ) • correction g f Y (correction g f X T)) := by
  have hb : bracket X Y = C.cov X Y + (-1 : ℝ) • C.cov Y X := by
    apply Subtype.ext
    funext p
    simpa only [LeviCivita.tangent_sub_as_add, section_add_apply, section_smul_apply] using
      LeviCivita.bracket_eq_cov_sub TorsionAndMetric.torsion_apply C hC.1 X Y p
  simp only [curvature, rescale_cov g f C Ĉ hC hĈ, map_add, correction_add_right, covCorrection]
  rw [show correction g f (bracket X Y) T =
      correction g f (C.cov X Y) T + (-1 : ℝ) • correction g f (C.cov Y X) T by
    rw [hb, correction_sub_left]]
  module

private theorem covCorrection_pair (g : PseudoMetric S) (f : GlobalSmooth S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C) (X Y Z T : Field S) (p : M) :
    g.form p ((covCorrection g f C X Y T).val p) (Z.val p) =
      hessian g C f p (X.val p) (Y.val p) * g.form p (T.val p) (Z.val p) +
      hessian g C f p (X.val p) (T.val p) * g.form p (Y.val p) (Z.val p) -
      g.form p (Y.val p) (T.val p) * hessian g C f p (X.val p) (Z.val p) := by
  have hPair :
      (act S X (pairing g Y T)).val p =
        g.form p ((C.cov X Y).val p) (T.val p) +
          g.form p (Y.val p) ((C.cov X T).val p) := by
    rw [← scalarDerivative_global]
    exact hC.2 X Y T p
  have hGrad : g.form p ((C.cov X (grad g f)).val p) (Z.val p) =
      hessian g C f p (X.val p) (Z.val p) := by
    rw [PseudoMetricData.hessian_apply]
    exact congrArg (fun v => g.form p v (Z.val p))
      (pointDerivative_global (tangentBundle S) C (grad g f) p X).symm
  have hAct (U : Field S) :
      differential f p ((C.cov X U).val p) =
        (act S X (act S U f)).val p - hessian g C f p (X.val p) (U.val p) := by
    rw [PseudoScalarCalculus.hessian_derivation g C hC f X U p,
      PseudoMetricData.differential_apply_field]
    ring
  have hPairVal : (pairing g Y T).val p = g.form p (Y.val p) (T.val p) := rfl
  have hGradVal : (grad g f).val p = gradient g f p := rfl
  simp only [covCorrection, correction, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    C.leibniz, section_add_apply, section_smul_apply, mulSection_apply, hPair, hPairVal, hGradVal,
    smul_eq_mul, hGrad, PseudoMetricData.gradient_pairing]
  simp only [pairing]
  rw [PseudoMetricData.differential_apply_field f Z p]
  rw [← PseudoMetricData.differential_apply_field f (C.cov X Y) p,
    ← PseudoMetricData.differential_apply_field f (C.cov X T) p, hAct, hAct]
  ring

private theorem correction_comp_pair (g : PseudoMetric S) (f : GlobalSmooth S)
    (X Y Z T : Field S) (p : M) :
    let d := differential f p
    let B := g.form p
    let x := X.val p
    let y := Y.val p
    let z := Z.val p
    let t := T.val p
    B ((correction g f X (correction g f Y T)).val p) z =
      d x * (d y * B t z + d t * B y z - B y t * d z) +
      (2 * d y * d t - B y t * gradientSquare g f p) * B x z -
      (d y * B x t + d t * B x y - B y t * d x) * d z := by
  dsimp only
  have hSquare : differential f p (gradient g f p) = gradientSquare g f p :=
    (PseudoMetricData.gradient_pairing g f p (gradient g f p)).symm
  have hFlat (v : TangentSpace S p) :
      g.form p v (gradient g f p) = differential f p v :=
    (g.symmetric p _ _).trans (PseudoMetricData.gradient_pairing g f p v)
  simp only [correction_value, LeviCivita.tangent_sub_as_add, smul_add, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    smul_smul, hSquare, hFlat, PseudoMetricData.gradient_pairing]
  ring

private theorem curvatureForm_fields (g : PseudoMetric S) (f : GlobalSmooth S)
    (C Ĉ : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hĈ : IsLeviCivita (rescale g f) Ĉ) (X Y Z T : Field S) (p : M) :
    let v := ![X.val p, Y.val p, Z.val p, T.val p]
    curvatureForm (rescale g f) Ĉ p v =
      Real.exp (2 * f.val p) *
        (curvatureForm g C p v - kulkarniNomizu (conformalCorrection g C f p) (g.form p) v) := by
  dsimp only
  simp only [PseudoMetricData.curvatureForm_apply]
  change Real.exp (2 * f.val p) *
      g.form p ((curvatureTensor Ĉ).val p (X.val p) (Y.val p) (T.val p)) (Z.val p) = _
  have hCurv (D : Connection (tangentBundle S)) :
      (curvatureTensor D).val p (X.val p) (Y.val p) (T.val p) =
        (curvature D X Y T).val p :=
    CurvatureAlgebra.curvatureFiber_apply D X Y T p
  rw [hCurv Ĉ, hCurv C]
  congr 1
  rw [curvature_change g f C Ĉ hC hĈ X Y T]
  simp only [section_add_apply, section_smul_apply,
    LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
    covCorrection_pair g f C hC, correction_comp_pair]
  have hKN : kulkarniNomizu (conformalCorrection g C f p) (g.form p)
      ![X.val p, Y.val p, Z.val p, T.val p] =
      conformalCorrection g C f p (X.val p) (Z.val p) * g.form p (Y.val p) (T.val p) +
      g.form p (X.val p) (Z.val p) * conformalCorrection g C f p (Y.val p) (T.val p) -
      conformalCorrection g C f p (X.val p) (T.val p) * g.form p (Y.val p) (Z.val p) -
      g.form p (X.val p) (T.val p) * conformalCorrection g C f p (Y.val p) (Z.val p) := rfl
  rw [hKN]
  simp only [PseudoMetricData.conformalCorrection_apply]
  rw [g.symmetric p (T.val p) (Z.val p), g.symmetric p (Y.val p) (X.val p),
    (PseudoScalarCalculus.hessian_symmetric g C hC f p).eq (Y.val p) (X.val p)]
  ring

theorem curvatureForm_rescale : Specs.curvatureForm_rescaleType.{u} := by
  intro n M _ S g f C Ĉ hC hĈ p
  apply MultilinearMap.ext
  intro v
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) p (v 0)
  obtain ⟨Y, hY⟩ := section_evaluation_surjective (tangentBundle S) p (v 1)
  obtain ⟨Z, hZ⟩ := section_evaluation_surjective (tangentBundle S) p (v 2)
  obtain ⟨T, hT⟩ := section_evaluation_surjective (tangentBundle S) p (v 3)
  have hv : ![X.val p, Y.val p, Z.val p, T.val p] = v := by
    funext i
    fin_cases i <;> assumption
  have h := curvatureForm_fields g f C Ĉ hC hĈ X Y Z T p
  dsimp only at h
  rw [hv] at h
  exact h

end Geo0701.ConformalCurvature
