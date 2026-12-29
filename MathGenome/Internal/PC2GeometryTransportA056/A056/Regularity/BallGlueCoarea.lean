import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.BallGlueCoarea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_COAREA
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory Metric Set
open scoped ENNReal
namespace A056

open ContinuousLinearMap in
private lemma radialJac {m : ℕ} (e : ℝ ≃ₗᵢ[ℝ] E 1) {x z : E (m+1)} (h : x ≠ z) :
    rowJacobianAtENNReal (fun y => e (dist y z)) x = 1 := by
  have hd : DifferentiableAt ℝ (fun y => ‖y‖) (x-z) :=
    (differentiableAt_id.norm ℝ (sub_ne_zero.mpr h))
  let D := fderiv ℝ (fun y : E (m+1) => ‖y‖) (x-z)
  have hd' : HasFDerivAt (fun y => dist y z) D x := by
    simpa [dist_eq_norm, D, Function.comp_def] using
      hd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
  let A := (e : ℝ →L[ℝ] E 1).comp D
  have ha : HasFDerivAt (fun y => e (dist y z)) A x :=
    (e : ℝ →L[ℝ] E 1).hasFDerivAt.comp x hd'
  have hD : ‖adjoint D‖ = 1 := (adjoint.norm_map D).trans (norm_fderiv_norm hd)
  have scale (r : ℝ) : ‖adjoint D r‖ = ‖adjoint D 1‖ * ‖r‖ := by
    calc
      _ = ‖adjoint D (r • (1 : ℝ))‖ := by simp
      _ = _ := by rw [map_smul, norm_smul, mul_comm]
  have unit : ‖adjoint D 1‖ = 1 := by
    apply le_antisymm
    · simpa [hD] using (adjoint D).le_opNorm 1
    · apply hD.ge.trans
      exact (adjoint D).opNorm_le_bound (norm_nonneg _) fun r => (scale r).le
  have gram : (adjoint (adjoint A)).comp (adjoint A) = 1 := by
    apply (adjoint A).norm_map_iff_adjoint_comp_self.mp
    intro y
    rw [show adjoint A = _ from adjoint_comp (e : ℝ →L[ℝ] E 1) D,
      LinearIsometryEquiv.adjoint_eq_symm, comp_apply, scale, unit, one_mul]
    exact e.symm.norm_map _
  rw [adjoint_adjoint] at gram
  have eq : A.toLinearMap.comp (LinearMap.adjoint A.toLinearMap) = LinearMap.id := by
    rw [adjoint_toLinearMap]
    exact congrArg (fun T : E 1 →L[ℝ] E 1 => T.toLinearMap) gram
  simp [rowJacobianAtENNReal, rowJacobianAt, ha.differentiableAt, ha.fderiv, rowJacobian, eq]

private lemma radialSlices {m : ℕ} (z : E (m+1)) (g : E (m+1) → ℝ≥0∞)
    (hg : AEMeasurable g (euclideanVolume (m+1))) :
    (∀ᵐ r : ℝ ∂volume, AEMeasurable g ((H (m : ℝ)).restrict (sphere z r))) ∧
    AEMeasurable (fun r => ∫⁻ x in sphere z r, g x ∂H (m : ℝ)) volume ∧
    (∫⁻ x, g x ∂euclideanVolume (m+1)) =
      ∫⁻ r, ∫⁻ x in sphere z r, g x ∂H (m : ℝ) ∂volume := by
  let e : ℝ ≃ₗᵢ[ℝ] E 1 :=
    ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by simp))).repr
  let f := fun x => e (dist x z)
  have lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [f, e.isometry.dist_eq, Real.dist_eq] using abs_dist_sub_le x y z
  have hl : LocallyLipschitzOn univ f :=
    fun _ _ => ⟨1, univ, Filter.univ_mem, lip.lipschitzOnWith⟩
  have J : rowJacobianAtENNReal f =ᵐ[euclideanVolume (m+1)] 1 := by
    filter_upwards [(euclideanVolume (m+1)).ae_ne z] with x hx
    exact radialJac e hx
  have hc := (coarea (k := 1) (n := m+1) le_rfl (by omega) isOpen_univ hl).1
  rw [Measure.restrict_univ, withDensity_congr_ae J, withDensity_one,
    Nat.add_sub_cancel] at hc
  obtain ⟨ha,hb,he⟩ := hc g hg
  have fib (r : ℝ) : fiber univ f (e r) = sphere z r := by
    ext x
    simp [fiber, f, dist_eq_norm]
  have hlint := e.measurePreserving.lintegral_comp_emb
    e.toHomeomorph.measurableEmbedding (sliceLIntegral (m : ℝ) univ f g)
  refine ⟨?_, ?_, he.trans (hlint.symm.trans ?_)⟩
  · filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae ha] with r hr
    simpa only [fib] using hr
  · simpa only [Function.comp_def, sliceLIntegral, fib] using
      hb.comp_quasiMeasurePreserving e.measurePreserving.quasiMeasurePreserving
  · simp only [sliceLIntegral, fib]

theorem ballGlueCoarea : BallGlueCoareaSpec.statement := by
  intro m s G hs hG z
  let d := fun x => ENNReal.ofReal |characteristic s x - characteristic G x|
  let S := fun r : ℝ => ∫⁻ x in sphere z r, d x ∂H (m : ℝ)
  have hd : AEMeasurable d (euclideanVolume (m+1)) := by
    have a : AEMeasurable (characteristic s) (euclideanVolume (m+1)) :=
      aemeasurable_const.indicator₀ hs
    have b : AEMeasurable (characteristic G) (euclideanVolume (m+1)) :=
      aemeasurable_const.indicator₀ hG
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (a.sub b).norm.ennreal_ofReal
  have bound (x) : d x ≤ 1 := by
    by_cases a : x ∈ s <;> by_cases b : x ∈ G <;>
      simp [d, characteristic, a, b]
  obtain ⟨hf,hS,_⟩ := radialSlices z d hd
  have weight (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
      (∫⁻ x, w (dist x z) * d x ∂euclideanVolume (m+1)) =
        ∫⁻ r, w r * S r ∂volume := by
    have h := radialSlices z (fun x => w (dist x z) * d x)
      ((hw.comp (measurable_id.dist measurable_const)).aemeasurable.mul hd)
    refine h.2.2.trans (lintegral_congr_ae ?_)
    filter_upwards [hf] with r hr
    dsimp only [S]
    rw [← lintegral_const_mul'' _ hr]
    apply setLIntegral_congr_fun isClosed_sphere.measurableSet
    intro x hx
    simp only [mem_sphere.mp hx]
  have fin (R : ℝ) : (∫⁻ r in Iic R, S r ∂volume) < ∞ := by
    let w := (Iic R).indicator (fun _ => (1 : ℝ≥0∞))
    have eq : (fun r => w r * S r) = (Iic R).indicator S := by
      ext r
      by_cases hr : r ≤ R <;> simp [w, hr]
    rw [← lintegral_indicator measurableSet_Iic, ← eq,
      ← weight w (measurable_const.indicator measurableSet_Iic)]
    refine lt_of_le_of_lt ?_ (measure_closedBall_lt_top
      (μ := euclideanVolume (m+1)) (x := z) (r := R))
    rw [← lintegral_indicator_one measurableSet_closedBall]
    apply lintegral_mono
    intro x
    by_cases hx : dist x z ≤ R
    · simpa [w, mem_closedBall, hx] using bound x
    · simp [w, mem_closedBall, hx]
  refine ⟨hS, ?_, ?_, weight⟩
  · have each (n : ℕ) : ∀ᵐ r : ℝ ∂volume, r ≤ (n : ℝ) → S r < ∞ :=
      (ae_restrict_iff' measurableSet_Iic).mp
        (ae_lt_top' hS.restrict (fin n).ne)
    filter_upwards [ae_all_iff.mpr each] with r hr
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact hr n hn.le
  · apply locallyIntegrable_iff.mpr
    intro K hK
    obtain ⟨R,hR⟩ := hK.bddAbove
    exact IntegrableOn.mono_set (t := Iic R)
      (integrable_toReal_of_lintegral_ne_top hS.restrict (fin R).ne) hR

end A056
