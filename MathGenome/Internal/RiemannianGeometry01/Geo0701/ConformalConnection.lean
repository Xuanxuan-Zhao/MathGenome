import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConformalConnection
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoMetricData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus

import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConformalMetric
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoLeviCivita
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoScalarCalculus
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.ConformalConnection

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BundleData
  SmoothManifolds.SectionExtensionData
open SmoothManifolds.FrameData (VectorSmoothAt)
open P202.ConnectionData P202.TorsionMetricData
open P202.Geometry
open Geo0701.PseudoMetricData.Specs
open Geo0701.ConformalMetric.Specs (rescale expTwo)
open Geo0701.PseudoKoszul.Specs (koszulRHS)
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

noncomputable def differenceTensor_conditional : Specs.differenceTensorType.{u} :=
  @Specs.differenceTensor.{u}

theorem differenceTensor_apply_conditional : Specs.differenceTensor_applyType.{u} := by
  intro n M _ S g f p x y
  change differential f p x • y + differential f p y • x +
    (-1 : ℝ) • (g.form p x y • gradient g f p) = _
  rw [LeviCivita.tangent_sub_as_add p]

private theorem pairing_smoothAt (g : PseudoMetric S) (Y Z : Field S) (p : M) :
    VectorSmoothAt S.smoothStructure.val (fun q => g.form q (Y.val q) (Z.val q)) p := by
  let B := tangentBundle S
  obtain ⟨i, hi⟩ := B.covers p
  have hY := SmoothManifolds.SectionExtension.coordinates_smoothAt B i hi (Y.property p)
  have hZ := SmoothManifolds.SectionExtension.coordinates_smoothAt B i hi (Z.property p)
  let coord (W : Field S) (q : M) := ((B.trivialization i) ⟨q, W.val q⟩).2
  let gram (j k : Fin n) (q : M) :=
    g.form q ((B.trivialization i).symm q (Pi.single j 1))
      ((B.trivialization i).symm q (Pi.single k 1))
  have hsum : VectorSmoothAt S.smoothStructure.val
      (fun q => ∑ j : Fin n, ∑ k : Fin n, coord Y q j * (coord Z q k * gram j k q)) p := by
    apply VectorSmoothAt.sum
    intro j
    apply VectorSmoothAt.sum
    intro k
    exact ScalarCalculus.vectorSmooth_mul
      (hY.postcomp (ContinuousLinearMap.proj j).contDiff)
      (ScalarCalculus.vectorSmooth_mul
        (hZ.postcomp (ContinuousLinearMap.proj k).contDiff) (g.smooth i j k p hi))
  apply hsum.congr
  have ho : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  filter_upwards [ho.mem_nhds hi] with q hq
  exact (SmoothMetrics.bilinear_coordinates (B.fiberCoordinates i q hq)
    (g.form q) (Y.val q) (Z.val q)).symm

theorem differenceTensor_smooth_conditional
    (hgrad : PseudoScalarCalculus.Specs.gradient_smoothType.{u}) :
    Specs.differenceTensor_smoothType.{u} := by
  intro n M _ S g f X Y
  let m : GlobalSmooth S := ⟨fun q => g.form q (X.val q) (Y.val q),
    (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr fun p =>
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (pairing_smoothAt g X Y p)⟩
  let G : Field S := ⟨gradient g f, hgrad g f⟩
  let W : Field S :=
    mulSection (act S X f) Y + mulSection (act S Y f) X +
      (-1 : ℝ) • mulSection m G
  have hW : (fun p => Specs.differenceTensor g f p (X.val p) (Y.val p)) = W.val := by
    funext p
    rw [differenceTensor_apply_conditional g f p, PseudoMetricData.differential_apply_field,
      PseudoMetricData.differential_apply_field]
    simp only [W, ConnectionForms.section_add_apply, ConnectionForms.section_smul_apply,
      ConnectionForms.mulSection_apply, neg_one_smul]
    rfl
  rw [hW]
  exact W.property

private theorem rescale_pair (g : PseudoMetric S) (f : GlobalSmooth S) (p : M)
    (x y : TangentSpace S p) :
    (rescale g f).form p x y = (expTwo f).val p * g.form p x y := rfl

private theorem rescale_pair_derivative
    (hd : ConformalMetric.Specs.differential_expTwoType.{u})
    (g : PseudoMetric S) (f : GlobalSmooth S) (X Y Z : Field S) (p : M) :
    scalarDerivative S (fun q => (rescale g f).form q (Y.val q) (Z.val q)) p (X.val p) =
      (expTwo f).val p *
        scalarDerivative S (fun q => g.form q (Y.val q) (Z.val q)) p (X.val p) +
      g.form p (Y.val p) (Z.val p) * ((expTwo f).val p * 2 * differential f p (X.val p)) := by
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (expTwo f).property p
  have hs := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf
  simp only [rescale_pair]
  rw [ScalarCalculus.scalarDerivative_mul hs (pairing_smoothAt g Y Z p)]
  have h := LinearMap.congr_fun (hd f p) (X.val p)
  change scalarDerivative S (expTwo f).val p (X.val p) =
    (2 * (expTwo f).val p) * differential f p (X.val p) at h
  rw [h, mul_comm (2 : ℝ) ((expTwo f).val p)]

theorem cov_sub_conditional
    (hd : ConformalMetric.Specs.differential_expTwoType.{u})
    (hk : PseudoLeviCivita.Specs.koszul_formulaType.{u}) :
    Specs.cov_subType.{u} := by
  intro n M _ S g f C Ĉ hC hĈ X Y p
  apply sub_eq_zero.mp
  apply (g.nondegenerate p).1
  intro z
  obtain ⟨Z, hZ⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p z
  rw [← hZ]
  simp only [LeviCivita.tangent_sub_as_add p, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.smul_left]
  have h₁ := hk g C hC X Y Z p
  have h₂ := hk (rescale g f) Ĉ hĈ X Y Z p
  let s : ℝ := (expTwo f).val p
  have hs : s ≠ 0 := Real.exp_ne_zero _
  have h₃ : koszulRHS (rescale g f) X Y Z p =
      s * (koszulRHS g X Y Z p + 2 *
        (differential f p (X.val p) * g.form p (Y.val p) (Z.val p) +
        differential f p (Y.val p) * g.form p (X.val p) (Z.val p) -
        g.form p (X.val p) (Y.val p) * differential f p (Z.val p))) := by
    unfold koszulRHS
    rw [rescale_pair_derivative hd g f X Y Z p, rescale_pair_derivative hd g f Y Z X p,
      rescale_pair_derivative hd g f Z X Y p]
    simp only [rescale_pair, show (expTwo f).val p = s from rfl]
    rw [g.symmetric p (Z.val p) (X.val p)]
    ring
  rw [h₃, rescale_pair, ← h₁] at h₂
  have h₄ : 2 * g.form p ((Ĉ.cov X Y).val p) (Z.val p) =
      2 * g.form p ((C.cov X Y).val p) (Z.val p) + 2 *
        (differential f p (X.val p) * g.form p (Y.val p) (Z.val p) +
        differential f p (Y.val p) * g.form p (X.val p) (Z.val p) -
        g.form p (X.val p) (Y.val p) * differential f p (Z.val p)) := by
    apply mul_left_cancel₀ hs
    rw [mul_left_comm]
    exact h₂
  rw [differenceTensor_apply_conditional g f p]
  simp only [LeviCivita.tangent_sub_as_add p, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.smul_left, PseudoMetricData.gradient_pairing]
  linarith only [h₄]

end Geo0701.ConformalConnection

universe v8_closure_f690d8a895819801_u0
theorem _root_.«Geo0701».«ConformalConnection».«cov_sub» : _root_.«Geo0701».«ConformalConnection».«Specs».«cov_subType».{v8_closure_f690d8a895819801_u0} :=
  @_root_.«Geo0701».«ConformalConnection».«cov_sub_conditional».{v8_closure_f690d8a895819801_u0} (@_root_.«Geo0701».«ConformalMetric».«differential_expTwo».{v8_closure_f690d8a895819801_u0}) (@_root_.«Geo0701».«PseudoLeviCivita».«koszul_formula».{v8_closure_f690d8a895819801_u0})
noncomputable def _root_.«Geo0701».«ConformalConnection».«differenceTensor» : _root_.«Geo0701».«ConformalConnection».«Specs».«differenceTensorType».{v8_closure_f690d8a895819801_u0} :=
  @_root_.«Geo0701».«ConformalConnection».«differenceTensor_conditional».{v8_closure_f690d8a895819801_u0}
theorem _root_.«Geo0701».«ConformalConnection».«differenceTensor_apply» : _root_.«Geo0701».«ConformalConnection».«Specs».«differenceTensor_applyType».{v8_closure_f690d8a895819801_u0} :=
  @_root_.«Geo0701».«ConformalConnection».«differenceTensor_apply_conditional».{v8_closure_f690d8a895819801_u0}
theorem _root_.«Geo0701».«ConformalConnection».«differenceTensor_smooth» : _root_.«Geo0701».«ConformalConnection».«Specs».«differenceTensor_smoothType».{v8_closure_f690d8a895819801_u0} :=
  @_root_.«Geo0701».«ConformalConnection».«differenceTensor_smooth_conditional».{v8_closure_f690d8a895819801_u0} (@_root_.«Geo0701».«PseudoScalarCalculus».«gradient_smooth».{v8_closure_f690d8a895819801_u0})
