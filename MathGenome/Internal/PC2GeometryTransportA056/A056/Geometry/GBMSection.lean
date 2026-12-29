import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBMSection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_METRIC

open scoped Pointwise
open Metric Module JointAnalysis.AN08
universe u
namespace A056.Geometry

private theorem ellipsoid_of_coordinates {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}
    (h : finrank ℝ W = k) (L : E k ≃ₗ[ℝ] W) :
    IsCenteredEllipsoid (L '' closedBall 0 1) := by
  subst k
  let i := (stdOrthonormalBasis ℝ W).repr
  refine ⟨i.toLinearEquiv.trans L, ?_⟩
  change L '' closedBall 0 1 = (L ∘ i) '' closedBall 0 1
  rw [Set.image_comp]
  congr 1
  ext x
  rw [i.image_eq_preimage_symm, Set.mem_preimage, mem_closedBall_zero_iff,
    mem_closedBall_zero_iff, i.symm.norm_map]

theorem bm_section : GBMSectionSpec.bm_section.{u} := by
  intro n K X g m e he V inst D hD
  let : FiniteDimensional ℝ X := e.symm.finiteDimensional
  let k := finrank ℝ V
  have hk : 0 < k := finrank_pos
  let : NeZero k := ⟨hk.ne'⟩
  have hr : finrank ℝ V = finrank ℝ (E k) := by simp [E, k]
  obtain ⟨h₁, T, ht, hi⟩ := BM.attained hr
  have hd : 0 < D := zero_lt_one.trans_le (h₁.trans hD)
  have hiD : ‖T.symm.toContinuousLinearMap‖ ≤ D := hi.le.trans hD
  let W := V.map e.toLinearMap
  let f : V ≃ₗ[ℝ] W := e.submoduleMap V
  let L : E k ≃ₗ[ℝ] W := T.symm.toLinearEquiv.trans
    ((LinearEquiv.smulOfNeZero ℝ V D⁻¹ (inv_ne_zero hd.ne')).trans f)
  have hw : finrank ℝ W = k := f.finrank_eq.symm
  refine ⟨hw, T, L '' closedBall 0 1, ht, hiD, rfl,
    ellipsoid_of_coordinates hw L, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    change e (↑(D⁻¹ • T.symm y) : X) ∈ (K : Set (E n))
    rw [← he]
    refine ⟨_, mem_closedBall_zero_iff.mpr ?_, rfl⟩
    change ‖D⁻¹ • T.symm y‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      inv_mul_le_iff₀ hd, mul_one]
    exact (T.symm.toContinuousLinearMap.unit_le_opNorm y
      (mem_closedBall_zero_iff.mp hy)).trans hiD
  · intro z hz
    obtain ⟨x, rfl⟩ := f.surjective z
    change e (x : X) ∈ (K : Set (E n)) at hz
    rw [← he, e.image_eq_preimage_symm, Set.mem_preimage, e.symm_apply_apply,
      mem_closedBall_zero_iff] at hz
    have hx : ‖T x‖ ≤ 1 :=
      (T.toContinuousLinearMap.unit_le_opNorm x hz).trans ht.le
    refine ⟨L (T x), ⟨T x, mem_closedBall_zero_iff.mpr hx, rfl⟩, ?_⟩
    change D • f (D⁻¹ • T.symm (T x)) = f x
    rw [T.symm_apply_apply, map_smul, smul_inv_smul₀ hd.ne']

end A056.Geometry
