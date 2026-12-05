import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.BallDifferentiation
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.RadonMeasureDifferentiation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace AN06.Maximal

open Specs.AN06.Maximal
open AN06.Geometry

noncomputable section

variable {d : ℕ} [NeZero d]

private theorem ae_singular_ball_ratio (σ : Measure (RadonPoint d))
    [IsFiniteMeasureOnCompacts σ] (hs : σ ⟂ₘ volume) :
    ∀ᵐ x ∂(volume : Measure (RadonPoint d)),
      Tendsto (fun r => (volume.real (ball x r))⁻¹ * σ.real (ball x r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ : Measure (RadonPoint d) := volume
  let v := IsUnifLocDoublingMeasure.vitaliFamily μ 0
  filter_upwards [v.ae_eventually_measure_zero_of_singular hs] with x hx
  have hclosed : Tendsto (fun r => σ (closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ
      (fun _ : ℝ => x) id tendsto_id (Eventually.of_forall fun r => by simp))
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hclosed
  simp only [ENNReal.toReal_zero] at hreal
  apply squeeze_zero (fun _ => mul_nonneg (inv_nonneg.mpr measureReal_nonneg) measureReal_nonneg)
    _ hreal
  intro r
  change (μ.real (ball x r))⁻¹ * σ.real (ball x r) ≤
    (σ (closedBall x r) / μ (closedBall x r)).toReal
  rw [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
    μ.addHaar_real_closedBall_eq_addHaar_real_ball, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (measureReal_mono ball_subset_closedBall
    (measure_closedBall_lt_top (μ := σ)).ne) (inv_nonneg.mpr measureReal_nonneg)

omit [NeZero d] in
private theorem bounded_measure_ne_top (μ : Measure (RadonPoint d))
    [IsFiniteMeasureOnCompacts μ] {E : Set (RadonPoint d)} (hE : Bornology.IsBounded E) :
    μ E ≠ ∞ := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball (0 : RadonPoint d)).mp hE
  exact ne_top_of_le_ne_top (measure_ball_lt_top (μ := μ)).ne (measure_mono hr)

omit [NeZero d] in
private theorem finiteOnCompacts_add (μ ν : Measure (RadonPoint d))
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (μ + ν) := by
  constructor
  intro K hK
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩

omit [NeZero d] in
private theorem integral_representative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : RadonPoint d → F} (hf : f =ᵐ[(volume : Measure (RadonPoint d))] g)
    (E : Set (RadonPoint d)) :
    (∫ y in E, f y ∂volume) = ∫ y in E, g y ∂volume :=
  integral_congr_ae (ae_restrict_of_ae hf)

private theorem ratios_of_ball_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ι : Type*} {L : Filter ι}
    (V S : Set (RadonPoint d) → F) (σ : Measure (RadonPoint d))
    [IsFiniteMeasureOnCompacts σ]
    (f : RadonPoint d → F) (hf : LocallyIntegrable f volume)
    (hV : ∀ E, MeasurableSet E → Bornology.IsBounded E →
      V E = S E + ∫ y in E, f y ∂volume)
    (hS : ∀ E, MeasurableSet E → Bornology.IsBounded E → ‖S E‖ ≤ σ.real E)
    {x : RadonPoint d} (hx : IsLebesguePoint f hf x)
    (hσ : Tendsto (fun r => (volume.real (ball x r))⁻¹ * σ.real (ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {r : ι → ℝ} (hr : Tendsto r L (𝓝[>] (0 : ℝ)))
    {c : ℝ} (hc : 0 < c) (E : ι → Set (RadonPoint d))
    (hE : ∀ᶠ i in L, MeasurableSet (E i) ∧ E i ⊆ ball x (r i) ∧
      ENNReal.ofReal c * volume (ball x (r i)) ≤ volume (E i)) :
    RadonRatioLimits L E V S (f x) := by
  have osc : Tendsto (fun r : ℝ => (volume.real (ball x r))⁻¹ *
      ∫ y in ball x r, ‖f y - f x‖ ∂volume) (𝓝[>] (0 : ℝ)) (𝓝 0) := hx
  have hcomparison : ∀ᶠ i in L, MeasurableSet (E i) ∧ E i ⊆ ball x (r i) ∧
      0 < volume.real (E i) ∧
      (volume.real (E i))⁻¹ ≤ c⁻¹ * (volume.real (ball x (r i)))⁻¹ := by
    filter_upwards [hr self_mem_nhdsWithin, hE] with i (hri : 0 < r i) ⟨hm, hsub, hvol⟩
    have hBpos : 0 < volume.real (ball x (r i)) :=
      ENNReal.toReal_pos (measure_ball_pos volume x hri).ne' measure_ball_lt_top.ne
    have hfin : volume (E i) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)
    have hvol' := ENNReal.toReal_mono hfin hvol
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hvol'
    have hp : 0 < c * volume.real (ball x (r i)) := mul_pos hc hBpos
    refine ⟨hm, hsub, hp.trans_le hvol', ?_⟩
    rw [← mul_inv]
    exact inv_anti₀ hp hvol'
  have hsingular : Tendsto (fun i => (volume.real (E i))⁻¹ • S (E i)) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlimit := tendsto_const_nhds (x := c⁻¹) |>.mul (hσ.comp hr)
    rw [mul_zero] at hlimit
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlimit
    filter_upwards [hcomparison] with i ⟨hm, hsub, hp, hinv⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    calc
      (volume.real (E i))⁻¹ * ‖S (E i)‖
          ≤ (volume.real (E i))⁻¹ * σ.real (ball x (r i)) :=
        mul_le_mul_of_nonneg_left
          ((hS _ hm (isBounded_ball.subset hsub)).trans
            (measureReal_mono hsub measure_ball_lt_top.ne)) (inv_nonneg.mpr hp.le)
      _ ≤ (c⁻¹ * (volume.real (ball x (r i)))⁻¹) * σ.real (ball x (r i)) :=
        mul_le_mul_of_nonneg_right hinv measureReal_nonneg
      _ = _ := mul_assoc _ _ _
  have haverage : Tendsto
      (fun i => (volume.real (E i))⁻¹ • ∫ y in E i, f y ∂volume) L (𝓝 (f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hlimit := tendsto_const_nhds (x := c⁻¹) |>.mul (osc.comp hr)
    rw [mul_zero] at hlimit
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlimit
    filter_upwards [hcomparison] with i ⟨hm, hsub, hp, hinv⟩
    have hEfinite : volume (E i) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)
    have hfB : IntegrableOn f (ball x (r i)) volume :=
      (hf.integrableOn_isCompact (isCompact_closedBall x (r i))).mono_set ball_subset_closedBall
    have hfE := hfB.mono_set hsub
    have hconst : IntegrableOn (fun _ : RadonPoint d => f x) (E i) volume :=
      integrableOn_const hEfinite
    have hsub_int : (volume.real (E i))⁻¹ • (∫ y in E i, f y ∂volume) - f x =
        (volume.real (E i))⁻¹ • ∫ y in E i, (f y - f x) ∂volume := by
      rw [integral_sub hfE hconst, integral_const, measureReal_restrict_apply_univ, smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    rw [hsub_int, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    have hle := norm_integral_le_integral_norm (μ := volume.restrict (E i))
      (fun y => f y - f x)
    have hmono :
        (∫ y in E i, ‖f y - f x‖ ∂volume) ≤ ∫ y in ball x (r i), ‖f y - f x‖ ∂volume :=
      setIntegral_mono_set (hfB.sub (integrableOn_const measure_ball_lt_top.ne)).norm
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub)
    calc
      (volume.real (E i))⁻¹ * ‖∫ y in E i, (f y - f x) ∂volume‖
          ≤ (volume.real (E i))⁻¹ * ∫ y in ball x (r i), ‖f y - f x‖ ∂volume :=
        mul_le_mul_of_nonneg_left (hle.trans hmono) (inv_nonneg.mpr hp.le)
      _ ≤ (c⁻¹ * (volume.real (ball x (r i)))⁻¹) *
          ∫ y in ball x (r i), ‖f y - f x‖ ∂volume :=
        mul_le_mul_of_nonneg_right hinv (integral_nonneg fun _ => norm_nonneg _)
      _ = _ := mul_assoc _ _ _
  refine ⟨?_, hsingular⟩
  have hsum := hsingular.add haverage
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hcomparison] with i ⟨hm, hsub, _, _⟩
  rw [hV _ hm (isBounded_ball.subset hsub), smul_add]

omit [NeZero d] in
private theorem cube_subset_ball (Q : Cube d) {x : RadonPoint d} (hx : x ∈ cubeSet Q) :
    cubeSet Q ⊆ ball x ((Real.sqrt d + 1) * (Q.2 : ℝ)) := by
  intro y hy
  rw [mem_ball, EuclideanSpace.dist_eq]
  have hcoord (i : Fin d) : dist (y i) (x i) ≤ (Q.2 : ℝ) := by
    rw [Real.dist_eq]
    have h₁ : |y i - Q.1 i| ≤ (Q.2 : ℝ) / 2 := hy i
    have h₂ : |x i - Q.1 i| ≤ (Q.2 : ℝ) / 2 := hx i
    have h₃ := abs_sub_le (y i) (Q.1 i) (x i)
    rw [abs_sub_comm (Q.1 i)] at h₃
    linarith
  calc
    √(∑ i, dist (y i) (x i) ^ 2) ≤ √(∑ _i : Fin d, (Q.2 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ dist_nonneg (hcoord i) 2)
    _ = Real.sqrt d * (Q.2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq Q.2.property.le]
    _ < _ := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) Q.2.property

omit [NeZero d] in
private theorem dyadicBox_subset_cubeSet (Q : Cube d) : dyadicBox Q ⊆ cubeSet Q := by
  intro x hx i
  obtain ⟨hlo, hhi⟩ := (mem_dyadicBox Q x).mp hx i
  change Q.1 i - (Q.2 : ℝ) / 2 ≤ x i at hlo
  change x i < Q.1 i - (Q.2 : ℝ) / 2 + Q.2 at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [NeZero d] in
/-- The same volume fraction works for every closed or half-open cube at every scale. -/
private theorem cube_ball_volume_fraction (x : RadonPoint d) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ENNReal.ofReal c * volume (ball x ((Real.sqrt d + 1) * ℓ)) = (ENNReal.ofReal ℓ) ^ d := by
  let K : ℝ := Real.sqrt d + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  let C : ℝ≥0∞ := ENNReal.ofReal (K ^ d) * volume (ball (0 : RadonPoint d) 1)
  have hC₀ : C ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hK _)).ne'
    (measure_ball_pos volume _ zero_lt_one).ne'
  have hCfin : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hCpos := ENNReal.toReal_pos hC₀ hCfin
  refine ⟨C.toReal⁻¹, inv_pos.mpr hCpos, fun ℓ hℓ => ?_⟩
  change ENNReal.ofReal C.toReal⁻¹ * volume (ball x (K * ℓ)) = _
  rw [ENNReal.ofReal_inv_of_pos hCpos, ENNReal.ofReal_toReal hCfin,
    Measure.addHaar_ball_of_pos volume x (mul_pos hK hℓ), finrank_euclideanSpace_fin,
    mul_pow, ENNReal.ofReal_mul (pow_nonneg hK.le _), ENNReal.ofReal_pow hℓ.le]
  rw [mul_right_comm (ENNReal.ofReal (K ^ d)), ← mul_assoc]
  change C⁻¹ * C * _ = _
  rw [ENNReal.inv_mul_cancel hC₀ hCfin, one_mul]

omit [NeZero d] in
private theorem tendsto_scaled_side {ι : Type*} {L : Filter ι} {ℓ : ι → ℝ}
    (hℓ : Tendsto ℓ L (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i => (Real.sqrt d + 1) * ℓ i) L (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin hℓ) (a := Real.sqrt d + 1)
  · filter_upwards [hℓ self_mem_nhdsWithin] with i (hi : 0 < ℓ i)
    exact mul_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one) hi

private theorem radon_density_of_singular_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (V S : Set (RadonPoint d) → F) (σ : Measure (RadonPoint d))
    [IsFiniteMeasureOnCompacts σ] (hσ : σ ⟂ₘ volume)
    (f : RadonPoint d → F) (hf : LocallyIntegrable f volume)
    (hV : ∀ E, MeasurableSet E → Bornology.IsBounded E →
      V E = S E + ∫ y in E, f y ∂volume)
    (hS : ∀ E, MeasurableSet E → Bornology.IsBounded E → ‖S E‖ ≤ σ.real E) :
    RadonDensityConclusion V S f := by
  refine ⟨hf, hV, ?_⟩
  filter_upwards [ae_differentiation_by_balls f hf, ae_singular_ball_ratio σ hσ] with x hx hsx
  have h {ι : Type} {L : Filter ι} {r : ι → ℝ} :=
    ratios_of_ball_bounds (L := L) V S σ f hf hV hS hx.1 hsx (r := r)
  obtain ⟨c, hc, hvol⟩ := cube_ball_volume_fraction x
  refine ⟨fun c' hc' E hE => h tendsto_id hc' E hE, ?_, ?_, ?_⟩
  · exact h tendsto_id zero_lt_one (ball x) (Eventually.of_forall fun r => by
      simp [measurableSet_ball])
  · let L : Filter (Cube d) := 𝓟 {Q : Cube d | Q.1 = x} ⊓
        comap (fun Q : Cube d => (Q.2 : ℝ)) (𝓝[>] (0 : ℝ))
    have hside : Tendsto (fun Q : Cube d => (Q.2 : ℝ)) L (𝓝[>] (0 : ℝ)) :=
      tendsto_inf_right tendsto_comap
    refine h (tendsto_scaled_side (d := d) hside) hc cubeSet ?_
    have hcenter : ∀ᶠ Q in L, Q.1 = x :=
      (eventually_mem_principal _).filter_mono inf_le_left
    filter_upwards [hcenter] with Q hQ
    refine ⟨measurableSet_cubeSet Q, cube_subset_ball Q ?_, ?_⟩
    · intro i
      simpa [← hQ] using (half_pos Q.2.property).le
    · rw [hvol _ Q.2.property, volume_cubeSet]
  · intro G _
    let L : Filter G.Index := 𝓟 {q : G.Index | x ∈ dyadicBox (G.cube q)} ⊓
      comap (fun q : G.Index => ((G.cube q).2 : ℝ)) (𝓝[>] (0 : ℝ))
    have hside : Tendsto (fun q : G.Index => ((G.cube q).2 : ℝ)) L (𝓝[>] (0 : ℝ)) :=
      tendsto_inf_right tendsto_comap
    refine h (tendsto_scaled_side (d := d) hside) hc (fun q => dyadicBox (G.cube q)) ?_
    have hcontains : ∀ᶠ q in L, x ∈ dyadicBox (G.cube q) :=
      (eventually_mem_principal _).filter_mono inf_le_left
    filter_upwards [hcontains] with q hq
    refine ⟨measurableSet_dyadicBox (G.cube q),
      (dyadicBox_subset_cubeSet (G.cube q)).trans
        (cube_subset_ball _ (dyadicBox_subset_cubeSet _ hq)), ?_⟩
    rw [hvol _ (G.cube q).2.property, volume_dyadicBox]

omit [NeZero d] in
private theorem locallyIntegrable_positive_density (ν : Measure (RadonPoint d))
    [IsFiniteMeasureOnCompacts ν] :
    LocallyIntegrable (fun x => (ν.rnDeriv volume x).toReal) volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  exact Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne

omit [NeZero d] in
private theorem positive_decomposition_on_bounded (ν : Measure (RadonPoint d))
    [IsFiniteMeasureOnCompacts ν] (E : Set (RadonPoint d))
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E) :
    ν.real E = (ν.singularPart volume).real E + ∫ y in E, (ν.rnDeriv volume y).toReal := by
  let μ : Measure (RadonPoint d) := volume
  have hdec := Measure.haveLebesgueDecomposition_add ν μ
  change ν.real E = (ν.singularPart μ).real E + ∫ y in E, (ν.rnDeriv μ y).toReal ∂μ
  rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity' hE]
  calc
    ν.real E = (ν.singularPart μ + μ.withDensity (ν.rnDeriv μ)).real E :=
      congrArg (fun ρ : Measure (RadonPoint d) => ρ.real E) hdec
    _ = _ := measureReal_add_apply
      (bounded_measure_ne_top _ hb) (bounded_measure_ne_top _ hb)

/-- Differentiation of a locally finite positive Radon measure and its singular part. -/
theorem positive_radon_differentiation : positiveRadonDifferentiationType := by
  intro d _ ν _ f hf
  refine radon_density_of_singular_bound ν.real (ν.singularPart volume).real
    (ν.singularPart volume) (Measure.mutuallySingular_singularPart _ _) f
      ((locallyIntegrable_positive_density ν).congr hf.symm) ?_ ?_
  · intro E hE hb
    rw [integral_representative hf, positive_decomposition_on_bounded ν E hE hb]
  · intro E _ _
    rw [Real.norm_of_nonneg measureReal_nonneg]

/-- Differentiation on bounded sets for a signed Radon measure represented by its
locally finite Jordan pair. -/
theorem signed_radon_differentiation : signedRadonDifferentiationType := by
  intro d _ νplus νminus _ _ _ f hf
  let σplus := νplus.singularPart volume
  let σminus := νminus.singularPart volume
  have : IsFiniteMeasureOnCompacts (σplus + σminus) := finiteOnCompacts_add _ _
  have hloc := (locallyIntegrable_positive_density νplus).sub
    (locallyIntegrable_positive_density νminus)
  refine radon_density_of_singular_bound (fun E => νplus.real E - νminus.real E)
    (fun E => σplus.real E - σminus.real E) (σplus + σminus)
    ((Measure.mutuallySingular_singularPart _ _).add_left
      (Measure.mutuallySingular_singularPart _ _)) f (hloc.congr hf.symm) ?_ ?_
  · intro E hE hb
    have hcl := hb.isCompact_closure
    have hplus := ((locallyIntegrable_positive_density νplus).integrableOn_isCompact hcl).mono_set
      subset_closure
    have hminus := ((locallyIntegrable_positive_density νminus).integrableOn_isCompact hcl).mono_set
      subset_closure
    rw [integral_representative hf, integral_sub hplus hminus,
      positive_decomposition_on_bounded νplus E hE hb,
      positive_decomposition_on_bounded νminus E hE hb]
    dsimp [σplus, σminus]
    ring
  · intro E _ hb
    rw [measureReal_add_apply (bounded_measure_ne_top σplus hb) (bounded_measure_ne_top σminus hb)]
    simpa only [Real.norm_of_nonneg measureReal_nonneg] using
      norm_sub_le (σplus.real E) (σminus.real E)

omit [NeZero d] in
private theorem signed_singular_variation (ν : SignedMeasure (RadonPoint d)) :
    (ν.singularPart volume).totalVariation ⟂ₘ volume := by
  rw [SignedMeasure.singularPart_totalVariation]
  exact (Measure.mutuallySingular_singularPart _ _).add_left
    (Measure.mutuallySingular_singularPart _ _)

/-- Differentiation of a finite complex Radon measure and its singular part. -/
theorem complex_radon_differentiation : complexRadonDifferentiationType := by
  intro d _ ν f hf
  let μ : Measure (RadonPoint d) := volume
  let s₁ := ν.re.singularPart μ
  let s₂ := ν.im.singularPart μ
  have : IsFiniteMeasureOnCompacts (s₁.totalVariation + s₂.totalVariation) :=
    finiteOnCompacts_add _ _
  let : ν.HaveLebesgueDecomposition μ := ⟨inferInstance, inferInstance⟩
  have hi := ν.integrable_rnDeriv μ
  refine radon_density_of_singular_bound ν (ν.singularPart μ)
    (s₁.totalVariation + s₂.totalVariation)
    ((signed_singular_variation ν.re).add_left (signed_singular_variation ν.im))
    f (hi.locallyIntegrable.congr hf.symm) ?_ ?_
  · intro E hE _
    have hdec := congrArg (fun s : ComplexMeasure (RadonPoint d) => s E)
      (ν.singularPart_add_withDensity_rnDeriv_eq (μ := μ))
    rw [add_apply, withDensityᵥ_apply hi hE] at hdec
    rw [integral_representative hf]
    exact hdec.symm
  · intro E hE _
    rw [measureReal_add_apply, ComplexMeasure.singularPart, SignedMeasure.toComplexMeasure_apply]
    exact (Complex.norm_le_abs_re_add_abs_im (⟨s₁ E, s₂ E⟩ : ℂ)).trans
      (add_le_add (s₁.norm_le_totalVariation E)
        (s₂.norm_le_totalVariation E))

end
end AN06.Maximal
