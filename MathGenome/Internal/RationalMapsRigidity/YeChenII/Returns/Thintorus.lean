import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Thintorus
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtThinSolve
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Contracting

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

noncomputable section

namespace YeChenII.ThinTorus

open ThinSpectrumSpec (Torus TorusL2 haar)
open ThinSolveSpec (mean constant lift)
open QcSpec (HasW12Derivatives HasWeakPartial PlaneLocallyL2 planePartial)
open DiskSpec (planeArea)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

open private constant_ae planeQuotient planeCell shift tile tileIndex mem_tileIndex
  map_restrict_tile planeQuotient_measurable planeQuotient_qmp quotient_shift
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtThinSolve
open private representative measurable_representative representative_measurePreserving
  quotient_representative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtThinSpectrum

private theorem constant_eq (c : ℂ) : constant c = Lp.const 2 haar c := by
  exact Lp.ext ((constant_ae c).trans (Lp.coeFn_const _ _ _).symm)

private theorem constant_norm (c : ℂ) : ‖constant c‖ = ‖c‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (constant_ae c)]
  rw [eLpNorm_const' c (by norm_num) (by simp)]
  simp

theorem fixedPoint : ThinTorusSpec.fixedPoint_type := by
  intro S b κ hb hκ hhalf
  let one : TorusL2 := constant 1
  have hone : (one : Torus → ℂ) =ᵐ[haar] fun _ => 1 := by
    change (constant 1 : Torus → ℂ) =ᵐ[haar] _
    rw [constant_eq]
    exact Lp.coeFn_const _ _ _
  have hmem (v : TorusL2) : MemLp (fun t => b t * v t) 2 haar := by
    refine MemLp.of_le_mul (c := (κ : ℝ)) (Lp.memLp v) (hb.mul (Lp.aestronglyMeasurable v)) ?_
    filter_upwards [hκ] with t ht
    rw [norm_mul]
    gcongr
  let mulB (v : TorusL2) : TorusL2 := (hmem v).toLp _
  have hmul (v : TorusL2) : (mulB v : Torus → ℂ) =ᵐ[haar] fun t => b t * v t :=
    (hmem v).coeFn_toLp
  have hdiff (v v' : TorusL2) : ‖mulB v - mulB v'‖ ≤ (κ : ℝ) * ‖v - v'‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (mulB v) (mulB v'), Lp.coeFn_sub v v', hmul v,
      hmul v', hκ] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂]
    change ‖mulB v t - mulB v' t‖ ≤ (κ : ℝ) * ‖v t - v' t‖
    rw [h₃, h₄, ← mul_sub, norm_mul]
    gcongr
  have hnorm (v : TorusL2) : ‖mulB v‖ ≤ (κ : ℝ) * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hmul v, hκ] with t ht ht'
    rw [ht, norm_mul]
    gcongr
  let F (v : TorusL2) := mulB (one + S v)
  have hF : ContractingWith κ F := by
    refine ⟨hhalf.trans_lt (by norm_num), LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
    change dist (mulB (one + S v)) (mulB (one + S v')) ≤ _
    simp only [dist_eq_norm]
    calc
      _ ≤ (κ : ℝ) * ‖(one + S v) - (one + S v')‖ := hdiff _ _
      _ = _ := by rw [add_sub_add_left_eq_sub, ← map_sub, LinearIsometry.norm_map]
  let w := hF.fixedPoint
  have hw : F w = w := hF.fixedPoint_isFixedPt
  have hest : ‖w‖ ≤ (κ : ℝ) * (1 + ‖w‖) := calc
    ‖w‖ = ‖F w‖ := congrArg norm hw.symm
    _ ≤ (κ : ℝ) * ‖one + S w‖ := hnorm _
    _ ≤ _ := by
      gcongr
      simpa [one, constant_norm] using norm_add_le one (S w)
  have hhalf' : (κ : ℝ) ≤ 1 / 2 := by exact_mod_cast hhalf
  have hbnd : ‖w‖ ≤ 2 * (κ : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hhalf') (norm_nonneg w)]
  refine ⟨w, hbnd, ?_⟩
  filter_upwards [hmul (one + S w), Lp.coeFn_add one (S w), hone] with t h₁ h₂ h₃
  calc
    w t = mulB (one + S w) t := congrArg (fun v : TorusL2 => v t) hw.symm
    _ = b t * (1 + S w t) := by
      rw [h₁, h₂]
      change b t * (one t + S w t) = _
      rw [h₃]

private theorem quotient_coordinate {L x y : ℝ} (hL : L ≠ 0)
    (h : ((x / L : ℝ) : AddCircle (1 : ℝ)) = ((y / L : ℝ) : AddCircle (1 : ℝ))) :
    ∃ k : ℤ, x = y + (k : ℝ) * L := by
  have hzero : (((x / L - y / L : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul, mul_one, ← sub_div] at hk
  linarith [eq_div_iff hL |>.mp hk]

private theorem coefficient_descends (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)
    (β : ℂ → ℂ) (κ : ℝ≥0) (hβ : Measurable β)
    (hx : Function.Periodic β (D : ℂ)) (hy : Function.Periodic β ((M : ℂ) * Complex.I))
    (hb : ∀ᵐ z ∂planeArea, ‖β z‖ ≤ κ) :
    ∃ b : Torus → ℂ, Measurable b ∧ (∀ᵐ t ∂haar, ‖b t‖ ≤ κ) ∧
      ∀ z, b (planeQuotient D M z) = β z := by
  let r : Torus → ℂ := Complex.measurableEquivPi.symm ∘ representative D M
  let b := β ∘ r
  have hr : MeasurePreserving r haar
      (ENNReal.ofReal ((D * M)⁻¹) • volume.restrict (planeCell D M)) :=
    ((ThinSpectrum.complexCell_measurePreserving D M).symm
      Complex.measurableEquivPi).comp (representative_measurePreserving hD hDM)
  refine ⟨b, hβ.comp hr.measurable, ?_, ?_⟩
  · have hh : ∀ᵐ z ∂ENNReal.ofReal ((D * M)⁻¹) • volume.restrict (planeCell D M), ‖β z‖ ≤ κ :=
      Measure.ae_smul_measure (ae_restrict_of_ae hb) _
    exact hr.quasiMeasurePreserving.ae hh
  · intro z
    let t := planeQuotient D M z
    have hq : planeQuotient D M (r t) = t := by
      change ThinSpectrumSpec.quotient D M _ = t
      rw [show ![(r t).re, (r t).im] = representative D M t from
        Complex.measurableEquivPi.apply_symm_apply (representative D M t)]
      exact quotient_representative hD (hD.trans_le hDM) t
    obtain ⟨m, hm⟩ := quotient_coordinate hD.ne' (congrFun hq 0)
    obtain ⟨n, hn⟩ := quotient_coordinate (hD.trans_le hDM).ne' (congrFun hq 1)
    have he : r t = z + (m • (D : ℂ) + n • ((M : ℂ) * Complex.I)) := by
      apply Complex.ext
      · simpa [zsmul_eq_mul] using hm
      · simpa [zsmul_eq_mul] using hn
    change β (r t) = β z
    rw [he]
    exact ((hx.zsmul m).add_period (hy.zsmul n)) z

private theorem mean_norm_le (w : TorusL2) : ‖mean w‖ ≤ ‖w‖ := by
  calc
    ‖mean w‖ ≤ ∫ t, ‖w t‖ ∂haar := norm_integral_le_integral_norm _
    _ = (eLpNorm w 1 haar).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable w)]
      exact integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable w)
    _ ≤ ‖w‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w)
        (eLpNorm_le_eLpNorm_of_exponent_le (f := (w : Torus → ℂ)) (by norm_num))

private theorem floor_card_bound (t : ℝ) (ht : 0 ≤ t) :
    ((Finset.Icc ⌊-t⌋ ⌊t⌋).card : ℝ) ≤ 2 * t + 2 := by
  have hle := Int.floor_mono (show -t ≤ t by linarith)
  have hc := Int.card_Icc_of_le (a := ⌊-t⌋) (b := ⌊t⌋) (by omega)
  have hcast := congrArg (fun n : ℤ => (n : ℝ)) hc
  push_cast at hcast
  linarith [Int.floor_le t, Int.lt_floor_add_one (-t)]

/-- A cell count that retains the factor of the horizontal period in tile area. -/
private theorem map_closedBall_le (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)
    (R : ℝ≥0) :
    (volume.restrict (closedBall (0 : ℂ) (R : ℝ))).map (planeQuotient D M) ≤
      (ENNReal.ofReal (2 * (R : ℝ) + 2 * M)) ^ 2 • haar := by
  have hM := hD.trans_le hDM
  let A := Finset.Icc ⌊-(R : ℝ) / D⌋ ⌊(R : ℝ) / D⌋
  let B := Finset.Icc ⌊-(R : ℝ) / M⌋ ⌊(R : ℝ) / M⌋
  let F := A.product B
  have hcover : closedBall (0 : ℂ) (R : ℝ) ⊆ ⋃ k : (↑F : Set (ℤ × ℤ)), tile D M k := by
    intro z hz
    have hzn : ‖z‖ ≤ (R : ℝ) := by simpa using hz
    have hx := abs_le.mp ((Complex.abs_re_le_norm z).trans hzn)
    have hy := abs_le.mp ((Complex.abs_im_le_norm z).trans hzn)
    have hi : tileIndex D M z ∈ F := by
      change (⌊z.re / D⌋, ⌊z.im / M⌋) ∈ A.product B
      rw [Finset.product_eq_sprod, Finset.mem_product]
      change _ ∈ Finset.Icc _ _ ∧ _ ∈ Finset.Icc _ _
      rw [Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨Int.floor_mono (div_le_div_of_nonneg_right hx.1 hD.le),
        Int.floor_mono (div_le_div_of_nonneg_right hx.2 hD.le)⟩,
        ⟨Int.floor_mono (div_le_div_of_nonneg_right hy.1 hM.le),
        Int.floor_mono (div_le_div_of_nonneg_right hy.2 hM.le)⟩⟩
    exact mem_iUnion_of_mem ⟨tileIndex D M z, hi⟩ (mem_tileIndex D M hM hD z)
  have hle : volume.restrict (closedBall (0 : ℂ) (R : ℝ)) ≤
      Measure.sum (fun k : (↑F : Set (ℤ × ℤ)) => volume.restrict (tile D M k)) :=
    (Measure.restrict_mono_set _ hcover).trans Measure.restrict_iUnion_le
  have hm := planeQuotient_measurable D M hD hDM
  refine (Measure.map_mono hle hm).trans ?_
  rw [Measure.map_sum hm.aemeasurable]
  simp_rw [map_restrict_tile D M hD hDM]
  have hsum : (Measure.sum (fun _ : (↑F : Set (ℤ × ℤ)) => ENNReal.ofReal (D * M) • haar)) =
      ((F.card : ℝ≥0∞) * ENNReal.ofReal (D * M)) • haar := by
    ext E hE
    simp [nsmul_eq_mul, mul_assoc]
  rw [hsum]
  apply IsOrderedSMul.smul_le_smul_right
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hA : (A.card : ℝ) * D ≤ 2 * (R : ℝ) + 2 * M := by
    have ha : (A.card : ℝ) ≤ 2 * ((R : ℝ) / D) + 2 := by
      simpa [A, neg_div] using floor_card_bound ((R : ℝ) / D) (by positivity)
    calc
      _ ≤ (2 * ((R : ℝ) / D) + 2) * D := mul_le_mul_of_nonneg_right ha hD.le
      _ = 2 * (R : ℝ) + 2 * D := by field_simp
      _ ≤ _ := by linarith
  have hB : (B.card : ℝ) * M ≤ 2 * (R : ℝ) + 2 * M := by
    have hb : (B.card : ℝ) ≤ 2 * ((R : ℝ) / M) + 2 := by
      simpa [B, neg_div] using floor_card_bound ((R : ℝ) / M) (by positivity)
    calc
      _ ≤ (2 * ((R : ℝ) / M) + 2) * M := mul_le_mul_of_nonneg_right hb hM.le
      _ = _ := by field_simp
  rw [show F.card = A.card * B.card from Finset.card_product A B]
  push_cast
  rw [show (A.card : ℝ) * (B.card : ℝ) * (D * M) =
    ((A.card : ℝ) * D) * ((B.card : ℝ) * M) by ring, pow_two]
  exact mul_le_mul hA hB (by positivity) (by positivity)

private theorem square_rpow_half (x : ℝ≥0∞) :
    (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem closedBall_area_le (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M) (R : ℝ≥0) :
    (volume.restrict (closedBall (0 : ℂ) (R : ℝ))) univ ≤
      (ENNReal.ofReal (2 * (R : ℝ) + 2 * M)) ^ 2 := by
  have h := map_closedBall_le D M hD hDM R univ
  rwa [Measure.map_apply (planeQuotient_measurable D M hD hDM) MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, measure_univ (μ := haar), smul_eq_mul, mul_one] at h

private theorem lift_closedBall_norm (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)
    (R : ℝ≥0) (u : TorusL2) :
    eLpNorm (lift D M u) 2 (volume.restrict (closedBall 0 (R : ℝ))) ≤
      ENNReal.ofReal (2 * (R : ℝ) + 2 * M) * ENNReal.ofReal ‖u‖ := by
  have hq : QuasiMeasurePreserving (planeQuotient D M)
      (volume.restrict (closedBall 0 (R : ℝ))) haar :=
    (planeQuotient_qmp D M hD hDM).mono_left (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  rw [show lift D M u = (u : Torus → ℂ) ∘ planeQuotient D M from rfl,
    ← eLpNorm_map_measure ((Lp.aestronglyMeasurable u).mono_ac hq.absolutelyContinuous)
      hq.measurable.aemeasurable]
  have h := eLpNorm_le_of_measure_le_smul (map_closedBall_le D M hD hDM R)
    (f := (u : Torus → ℂ)) (p := 2)
  norm_num [one_div, ENNReal.smul_def] at h
  simpa only [square_rpow_half, ofReal_norm, Lp.enorm_def] using h

private theorem continuous_locallyL2 {f : ℂ → ℂ} (hf : Continuous f) :
    PlaneLocallyL2 univ f := by
  intro K hK _
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  change MemLp f 2 (volume.restrict K)
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz
  exact hC (mem_image_of_mem _ hz)

private theorem weakPartial_add_smooth {f g a : ℂ → ℂ} (e : ℂ) (b : ℂ)
    (h : HasWeakPartial univ e f g) (ha : Differentiable ℝ a)
    (hb : ∀ z, planePartial e a z = b) :
    HasWeakPartial univ e (fun z => a z + f z) (fun z => b + g z) := by
  have hl : LocallyIntegrable a volume := ha.continuous.locallyIntegrable
  have hlb : LocallyIntegrable (fun _ : ℂ => b) volume := continuous_const.locallyIntegrable
  refine ⟨isOpen_univ, (hl.locallyIntegrableOn _).add h.2.1,
    (hlb.locallyIntegrableOn _).add h.2.2.1, ?_⟩
  intro φ _
  have htest := h.2.2.2 φ (subset_univ _)
  have hφ : Continuous (planePartial e φ) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφK : HasCompactSupport (planePartial e φ) :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)
  have hleft : Integrable (fun z => b * φ z) volume :=
    (continuous_const.mul φ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left φ.hasCompactSupport)
  have hright : Integrable (fun z => a z * planePartial e φ z) volume :=
    (ha.continuous.mul hφ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφK)
  have haφ : Integrable (fun z => a z * φ z) volume :=
    (ha.continuous.mul φ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left φ.hasCompactSupport)
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := a) (g := φ) (v := e)
    (by
      change Integrable (fun z => planePartial e a z * φ z) volume
      simpa only [hb] using hleft) hright haφ
    (fun z _ => ha z) (fun z _ => φ.contDiff.differentiable (by simp) z)
  change (∫ z, a z * planePartial e φ z) = -(∫ z, planePartial e a z * φ z) at hparts
  simp only [hb] at hparts
  have hg : Integrable (fun z => g z * φ z) volume :=
    (locallyIntegrableOn_univ.mp h.2.2.1).integrable_smul_right_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport
  have hf : Integrable (fun z => f z * planePartial e φ z) volume :=
    (locallyIntegrableOn_univ.mp h.2.1).integrable_smul_right_of_hasCompactSupport hφ hφK
  simp only [QcSpec.planeTestPairing, Measure.restrict_univ, DiskSpec.planeArea] at htest ⊢
  simp_rw [add_mul]
  rw [integral_add hleft hg, integral_add hright hf, hparts, neg_add, neg_neg, htest]

private def affinePart (c : ℂ) (z : ℂ) : ℂ := z + c * (star z - z)

private theorem affinePart_fderiv (c z e : ℂ) :
    planePartial e (affinePart c) z = affinePart c e := by
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := z)
  have hi := (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L e)
    ((hi.add ((hc.sub hi).const_mul c)).fderiv)

private theorem affinePart_differentiable (c : ℂ) : Differentiable ℝ (affinePart c) :=
  differentiable_id.add ((Complex.differentiable_conj.sub differentiable_id).const_mul c)

private theorem add_affine {u ux uy : ℂ → ℂ} (c : ℂ)
    (h : HasW12Derivatives univ u ux uy) :
    HasW12Derivatives univ (fun z => affinePart c z + u z)
      (fun z => affinePart c 1 + ux z) (fun z => affinePart c Complex.I + uy z) := by
  refine ⟨?_, ?_, ?_, weakPartial_add_smooth 1 _ h.2.2.2.1 (affinePart_differentiable c)
    (fun _ => affinePart_fderiv c _ _),
    weakPartial_add_smooth Complex.I _ h.2.2.2.2 (affinePart_differentiable c)
    (fun _ => affinePart_fderiv c _ _)⟩
  · exact fun K hK hKU =>
      (continuous_locallyL2 (affinePart_differentiable c).continuous K hK hKU).add (h.1 K hK hKU)
  · exact fun K hK hKU =>
      (continuous_locallyL2 continuous_const K hK hKU).add (h.2.1 K hK hKU)
  · exact fun K hK hKU =>
      (continuous_locallyL2 continuous_const K hK hKU).add (h.2.2.1 K hK hKU)

private theorem error_norm (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)
    (R : ℝ≥0) (u : TorusL2) (c : ℂ) :
    eLpNorm (fun z => affinePart c z + lift D M u z - z) 2
       (volume.restrict (closedBall 0 (R : ℝ))) ≤
     ENNReal.ofReal ((2 * (R : ℝ) + 2 * M) * (2 * (R : ℝ) * ‖c‖ + ‖u‖)) := by
  have hM := hD.trans_le hDM
  let K := closedBall (0 : ℂ) (R : ℝ)
  let a : ℂ → ℂ := fun z => c * (star z - z)
  have ha : Continuous a := continuous_const.mul (Complex.continuous_conj.sub continuous_id)
  have hbound : ∀ᵐ z ∂(volume : Measure ℂ).restrict K, ‖a z‖ ≤ 2 * (R : ℝ) * ‖c‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) measurableSet_closedBall] with z hz
    have hz' : ‖z‖ ≤ (R : ℝ) := by simpa [K] using hz
    calc
      ‖a z‖ = ‖c‖ * ‖star z - z‖ := norm_mul ..
      _ ≤ ‖c‖ * (‖star z‖ + ‖z‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg c)
      _ ≤ 2 * (R : ℝ) * ‖c‖ := by
        simpa [two_mul, mul_comm ‖c‖] using
          (mul_le_mul_of_nonneg_left (add_le_add hz' hz') (norm_nonneg c))
  have harr := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) ha.aestronglyMeasurable hbound
  have hpow :
      ((volume : Measure ℂ).restrict K univ) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * (R : ℝ) + 2 * M) := by
    refine (ENNReal.rpow_le_rpow (closedBall_area_le D M hD hDM R) (by norm_num)).trans_eq ?_
    exact square_rpow_half _
  have hnorm : eLpNorm a 2 (volume.restrict K) ≤
      ENNReal.ofReal (2 * (R : ℝ) + 2 * M) * ENNReal.ofReal (2 * (R : ℝ) * ‖c‖) := by
    refine harr.trans ?_
    norm_num only [ENNReal.toReal_ofNat]
    gcongr
  have he : (fun z => affinePart c z + lift D M u z - z) = a + lift D M u := by
    funext z
    change z + a z + lift D M u z - z = a z + lift D M u z
    abel
  rw [he]
  refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add hnorm
    (lift_closedBall_norm D M hD hDM R u)).trans_eq ?_)
  rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]

private theorem affine_bar (c x y : ℂ) :
    QcSpec.wirtingerBar (affinePart c 1 + x) (affinePart c Complex.I + y) =
      c + QcSpec.wirtingerBar x y := by
  simp [affinePart, QcSpec.wirtingerBar, mul_add, mul_sub, ← mul_assoc]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem affine_z (c x y : ℂ) :
    QcSpec.wirtingerZ (affinePart c 1 + x) (affinePart c Complex.I + y) =
      1 - c + QcSpec.wirtingerZ x y := by
  simp [affinePart, QcSpec.wirtingerZ, mul_add, mul_sub, ← mul_assoc]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem solve : ThinTorusSpec.solve_type := by
  intro M hM
  let C (R : ℝ≥0) : ℝ≥0 :=
    ⟨(2 * (R : ℝ) + 2 * M) * (4 * (R : ℝ) + 4 * (M / Real.pi)), by positivity⟩
  refine ⟨C, ?_⟩
  intro d hd hDM β κ hβ hβx hβy hβbound hhalf
  let D := |d|
  have hD : 0 < D := abs_pos.mpr hd
  have habs {α : Type} (f : ℂ → α) :
      Function.Periodic f (D : ℂ) ↔ Function.Periodic f (d : ℂ) := by
    change Function.Periodic f (↑|d| : ℂ) ↔ _
    rcases le_or_gt 0 d with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Complex.ofReal_neg]
      exact ⟨fun hp => by simpa using hp.neg, fun hp => hp.neg⟩
  obtain ⟨b, hb, hbound, hdesc⟩ :=
    coefficient_descends D M hD hDM β κ hβ ((habs β).2 hβx) hβy hβbound
  obtain ⟨U, X, Y, S, hS⟩ := ThinSolve.solve D M hD hDM
  obtain ⟨w, hw, hfix⟩ := fixedPoint S b κ hb.aestronglyMeasurable hbound hhalf
  obtain ⟨hmean, hnorm, _, hW, hbar, hz⟩ := hS w
  let c := mean w
  let H (z : ℂ) := affinePart c z + lift D M (U w) z
  let dx (z : ℂ) := affinePart c 1 + lift D M (X w) z
  let dy (z : ℂ) := affinePart c Complex.I + lift D M (Y w) z
  refine ⟨w, U w, S, H, dx, dy, hw, hmean, fun _ => rfl, add_affine c hW, ?_, ?_, ?_⟩
  · have hshift : shift D M (1, 0) = (D : ℂ) := by apply Complex.ext <;> simp [shift]
    have hperiod : Function.Periodic (planeQuotient D M) (D : ℂ) := by
      intro z
      exact hshift ▸ quotient_shift D M hD hDM (1, 0) z
    apply Eventually.of_forall
    intro z
    have hlift : lift D M (U w) (z + (d : ℂ)) = lift D M (U w) z :=
      congrArg (fun t => U w t) ((habs _).mp hperiod z)
    dsimp only [H]
    rw [hlift]
    simp only [affinePart, star_add, Complex.star_def, Complex.conj_ofReal]
    ring
  · have hf := (planeQuotient_qmp D M hD hDM).ae hfix
    filter_upwards [hf, hbar, hz] with z h₁ h₂ h₃
    change lift D M w z = b (planeQuotient D M z) * (1 + lift D M (S w) z) at h₁
    have Hb : QcSpec.wirtingerBar (dx z) (dy z) = lift D M w z := by
      dsimp only [dx, dy]
      rw [affine_bar, h₂]
      dsimp [c]
      ring
    have Hz : QcSpec.wirtingerZ (dx z) (dy z) = 1 + lift D M (S w) z := by
      dsimp only [dx, dy]
      rw [affine_z, h₃]
      dsimp [c]
      ring
    exact ⟨Hb, by rw [Hb, Hz, h₁, hdesc], Hz⟩
  · intro R
    have hc : ‖c‖ ≤ 2 * (κ : ℝ) := (mean_norm_le w).trans hw
    have hu : ‖U w‖ ≤ (4 * (M / Real.pi)) * (κ : ℝ) := calc
      _ ≤ (M / Real.pi) * ‖w - constant c‖ := hnorm
      _ ≤ (M / Real.pi) * (‖w‖ + ‖c‖) := by
        gcongr
        simpa [constant_norm] using norm_sub_le w (constant c)
      _ ≤ (M / Real.pi) * (2 * (κ : ℝ) + 2 * (κ : ℝ)) := by gcongr
      _ = _ := by ring
    refine (error_norm D M hD hDM R (U w) c).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change (2 * (R : ℝ) + 2 * M) * (2 * (R : ℝ) * ‖c‖ + ‖U w‖) ≤
      ((2 * (R : ℝ) + 2 * M) * (4 * (R : ℝ) + 4 * (M / Real.pi))) * (κ : ℝ)
    calc
      _ ≤ (2 * (R : ℝ) + 2 * M) *
          (2 * (R : ℝ) * (2 * (κ : ℝ)) + (4 * (M / Real.pi)) * (κ : ℝ)) := by
        gcongr
      _ = _ := by ring

end YeChenII.ThinTorus
