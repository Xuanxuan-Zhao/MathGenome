import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056
namespace MassRatioData
abbrev ambientWeight := @Varifold.ambientWeight
abbrev admissibleRadius := @Varifold.admissibleRadius
abbrev ballMass := @Varifold.ballMass
abbrev massRatio := @Varifold.massRatio
abbrev theta := @Varifold.theta
abbrev HasTheta := @Varifold.HasTheta
abbrev densityExists := @Varifold.densityExists
abbrev lowerTheta := @Varifold.lowerTheta
abbrev rescaleDiffeo := @Varifold.rescaleDiffeo
abbrev rescale := @Varifold.rescale
end MassRatioData

namespace Varifold
variable {N m : ℕ} {U : Set (E N)} (V : Varifold U m)

theorem densityRatio_massRatio (a : E N) (r : ℝ) (hr : 0 < r) :
    densityRatio m V.ambientWeight a r = V.massRatio a r / ω m := by
  have h : ENNReal.ofReal r ^ m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  simp only [densityRatio, massRatio, ballMass, div_eq_mul_inv,
    ENNReal.mul_inv (.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (.inr h),
    mul_assoc, mul_comm (ω m)⁻¹]

theorem theta_eq_lowerTheta (a : E N) (h : V.densityExists a) :
    V.theta a = V.lowerTheta a := by
  obtain ⟨c, hc⟩ := h
  change Tendsto _ _ (𝓝 c) at hc
  exact hc.limUnder_eq.trans hc.liminf_eq.symm

-- Approximation from below only needs monotonicity of the numerator.
theorem lowerTheta_rat (a : E N) :
    V.lowerTheta a = ⨆ b : ℚ, ⨆ (_ : 0 < b), ⨅ q : ℚ, ⨅ (_ : q ∈ Set.Ioo 0 b),
      densityRatio m V.ambientWeight a q := by
  rw [lowerTheta, (nhdsGT_basis (0 : ℝ)).liminf_eq_iSup_iInf]
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    obtain ⟨b, hb, hbr⟩ := exists_rat_btwn hr
    refine le_iSup₂_of_le b (Rat.cast_pos.mp hb) (le_iInf₂ fun q hq => ?_)
    exact iInf₂_le (q : ℝ) ⟨Rat.cast_pos.mpr hq.1, (Rat.cast_lt.mpr hq.2).trans hbr⟩
  refine iSup₂_le fun b hb => le_iSup₂_of_le (b : ℝ) (Rat.cast_pos.mpr hb)
    (le_iInf₂ fun r hr => ?_)
  let c := ⨅ q : ℚ, ⨅ (_ : q ∈ Set.Ioo 0 b), densityRatio m V.ambientWeight a q
  have hp : ENNReal.ofReal r ^ m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr.1).ne'
  have hw : ω m ≠ 0 := (Metric.measure_ball_pos (euclideanVolume m) 0 one_pos).ne'
  have hf : ω m ≠ ∞ := measure_ball_lt_top.ne
  apply (ENNReal.le_div_iff_mul_le (.inl (mul_ne_zero hw hp))
    (.inl (ENNReal.mul_ne_top hf (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))).mpr
  obtain ⟨u, _, hu, ht⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_mono r
  have ht' := ((ENNReal.continuous_pow m).tendsto _).comp
    ((ENNReal.continuous_ofReal.tendsto _).comp ht)
  apply le_of_tendsto (ENNReal.Tendsto.const_mul (a := c)
    (ENNReal.Tendsto.const_mul (a := ω m) ht' (.inr hf)) (.inl (mul_ne_zero hw hp)))
  filter_upwards [ht.eventually (lt_mem_nhds hr.1)] with n hn
  have hq : u n ∈ Set.Ioo 0 b :=
    ⟨Rat.cast_pos.mp hn, Rat.cast_lt.mp ((show (u n : ℝ) < r from hu n).trans hr.2)⟩
  have hle : c ≤ densityRatio m V.ambientWeight a (u n) := iInf₂_le (u n) hq
  exact (ENNReal.mul_le_of_le_div hle).trans
    (measure_mono (Metric.ball_subset_ball (le_of_lt (hu n))))

theorem measurable_lowerTheta : Measurable V.lowerTheta := by
  have : IsLocallyFiniteMeasure V.val := V.property.2.2.2.1
  have : SFinite V.ambientWeight := by unfold ambientWeight weight; infer_instance
  rw [show V.lowerTheta = _ from funext (V.lowerTheta_rat)]
  refine Measurable.iSup fun b => Measurable.iSup fun _ =>
    Measurable.iInf fun q => Measurable.iInf fun _ => ?_
  have hs : MeasurableSet {p : E N × E N | dist p.2 p.1 < (q : ℝ)} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact (measurable_measure_prodMk_left (ν := V.ambientWeight) hs).div_const _

theorem fderiv_eta (a x : E N) (r : ℝ) :
    fderiv ℝ (η a r) x = r⁻¹ • ContinuousLinearMap.id ℝ (E N) :=
  (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul r⁻¹).fderiv

theorem planeImage_eta (S : G N m) (a x : E N) (r : ℝ) (hr : 0 < r) :
    planeImage (fderiv ℝ (η a r) x) S = S := by
  rw [fderiv_eta]
  have he : (planeSubspace S).map
      (r⁻¹ • ContinuousLinearMap.id ℝ (E N)).toLinearMap = planeSubspace S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (planeSubspace S).smul_mem r⁻¹ hz
    · intro hy
      exact ⟨r • y, (planeSubspace S).smul_mem r hy, inv_smul_smul₀ hr.ne' y⟩
  apply Subtype.ext
  unfold planeImage
  dsimp only
  split
  · dsimp only
    refine (congrArg (fun T : Submodule ℝ (E N) => T.starProjection) he).trans ?_
    exact (isStarProjection_iff_eq_starProjection_range.mp S.property.1).choose_spec.symm
  · rfl

theorem planeJacobian_eta (S : G N m) (a x : E N) (r : ℝ) (hr : 0 < r) :
    planeJacobian (fderiv ℝ (η a r) x) S = r⁻¹ ^ m := by
  rw [fderiv_eta]
  let A := ((r⁻¹ • ContinuousLinearMap.id ℝ (E N)).comp (planeSubspace S).subtypeL).toLinearMap
  have he : (LinearMap.adjoint A).comp A =
      (r⁻¹ ^ 2) • (LinearMap.id : planeSubspace S →ₗ[ℝ] planeSubspace S) := by
    apply LinearMap.ext
    intro y
    apply ext_inner_right ℝ
    intro z
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    change inner ℝ (r⁻¹ • (y : E N)) (r⁻¹ • (z : E N)) = inner ℝ (r⁻¹ ^ 2 • y) z
    rw [real_inner_smul_left, real_inner_smul_right, Submodule.coe_inner, Submodule.coe_smul_of_tower,
      real_inner_smul_left, sq, mul_assoc]
  change Real.sqrt (LinearMap.det ((LinearMap.adjoint A).comp A)) = _
  have hd : Module.finrank ℝ (planeSubspace S) = m := S.property.2
  rw [he, LinearMap.det_smul, LinearMap.det_id, mul_one, hd, ← pow_mul,
    Nat.mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr hr.le) _)]

theorem measurable_rescale_bundleMap (a : E N) (r : ℝ) (hr : 0 < r) :
    Measurable (bundleMap (m := m) (V.rescaleDiffeo a r hr)) := by
  have he : bundleMap (m := m) (V.rescaleDiffeo a r hr) =
      fun z : GrassmannBundle U m =>
        (⟨η a r z.1, Set.mem_image_of_mem _ z.1.property⟩, z.2) := by
    funext z
    exact Prod.ext rfl (planeImage_eta z.2 a z.1 r hr)
  rw [he]
  have hc : Continuous (η a r) := by unfold η; fun_prop
  exact (hc.measurable.comp (measurable_subtype_coe.comp measurable_fst)).subtype_mk.prodMk
    measurable_snd

theorem rescale_weight (a : E N) (r : ℝ) (hr : 0 < r) :
    (V.rescale a r hr).map (fun z => z.1.val) = blowUp m V.ambientWeight a r := by
  have hb := V.measurable_rescale_bundleMap a r hr
  have hc : Continuous (η a r) := by unfold η; fun_prop
  have hj : (fun z : GrassmannBundle U m =>
      ENNReal.ofReal (planeJacobian (fderiv ℝ (V.rescaleDiffeo a r hr).val.1 z.1) z.2)) =
      fun _ => (ENNReal.ofReal r ^ m)⁻¹ := by
    funext z
    change ENNReal.ofReal (planeJacobian (fderiv ℝ (η a r) z.1) z.2) = _
    rw [planeJacobian_eta _ _ _ _ hr, ENNReal.ofReal_pow (inv_nonneg.mpr hr.le),
      ENNReal.ofReal_inv_of_pos hr, ENNReal.inv_pow]
  change (V.rescale a r hr).map (Subtype.val ∘ Prod.fst) = _
  rw [rescale, push, hj, withDensity_const,
    Measure.map_map (measurable_subtype_coe.comp measurable_fst) hb,
    Measure.map_smul _ ((measurable_subtype_coe.comp measurable_fst).comp hb).aemeasurable,
    blowUp, ambientWeight, weight, Measure.map_map measurable_subtype_coe measurable_fst,
    Measure.map_map hc.measurable (measurable_subtype_coe.comp measurable_fst)]
  rfl

end Varifold
end A056
