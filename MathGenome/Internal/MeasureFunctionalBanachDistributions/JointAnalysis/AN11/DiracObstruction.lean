import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.DiracObstruction
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.MollifierTests

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace JointAnalysis.AN11
open Expected (Ambient)

variable {d : ℕ}

private lemma localized_point (χ : TestSpace ℂ (Ambient d)) (ξ : Space d) :
    Expected.localizedFourierValue (pointMass ℂ (Ambient d) 0) χ ξ = χ 0 := by
  change Complex.exp (-2 * Real.pi * Complex.I *
    ∑ j : Fin d, (((0 : Space d) j : ℝ) : ℂ) * (ξ j : ℂ)) * χ 0 = _
  simp

private lemma away_cutoff (x : Space d) (hx : x ≠ 0) :
    ∃ χ : TestSpace ℂ (Ambient d), (∀ᶠ y in 𝓝 x, χ y = 1) ∧ χ 0 = 0 := by
  let V : Opens (Space d) := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  obtain ⟨f, _, U, hU, _, hf⟩ := cutoff d V ⟨{x}, isCompact_singleton⟩
    (Set.singleton_subset_iff.mpr hx)
  let g : TestSpace ℝ (Ambient d) := ⟨f, f.contDiff, f.hasCompactSupport, Set.subset_univ _⟩
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM g, ?_, ?_⟩
  · filter_upwards [U.isOpen.mem_nhds (hU (Set.mem_singleton x))] with y hy
    change (f y : ℂ) = 1
    rw [hf y hy, Complex.ofReal_one]
  · change (f 0 : ℂ) = 0
    have h : f 0 = 0 := by
      by_contra hn
      exact f.tsupport_subset (subset_tsupport f hn) rfl
    rw [h, Complex.ofReal_zero]

theorem diracWavefront : Expected.diracWavefront := by
  intro d
  dsimp only
  constructor
  · intro χ hχ ξ
    exact (localized_point χ ξ).trans hχ.self_of_nhds
  ext ⟨x, ξ⟩
  constructor
  · rintro ⟨_, hξ, h⟩
    refine ⟨?_, hξ⟩
    change x = 0
    by_contra hx
    obtain ⟨χ, hχ, h0⟩ := away_cutoff x hx
    apply h
    refine ⟨χ, hχ, {0}ᶜ, ⟨isClosed_singleton.isOpen_compl, fun h => h rfl,
      fun η hη t ht => smul_ne_zero ht.ne' (show η ≠ 0 from hη)⟩, hξ, ?_⟩
    intro N
    refine ⟨0, fun η _ => ?_⟩
    simp [localized_point, h0]
  · rintro ⟨hx, hξ⟩
    change x = 0 at hx
    change ξ ≠ 0 at hξ
    subst x
    refine ⟨Set.mem_univ _, hξ, ?_⟩
    rintro ⟨χ, hχ, Γ, hΓ, hmem, hdec⟩
    obtain ⟨C, hC⟩ := hdec 1
    let t := (|C| + 1) / ‖ξ‖
    have hn := norm_pos_iff.mpr hξ
    have ht : 0 < t := by unfold t; positivity
    have h := hC _ (hΓ.2.2 ξ hmem t ht)
    have h0 : χ 0 = 1 := hχ.self_of_nhds
    rw [localized_point, h0, norm_one, pow_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, show t * ‖ξ‖ = |C| + 1 from div_mul_cancel₀ _ hn.ne',
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h
    linarith [le_abs_self C]

theorem diracConormal : Expected.diracConormal := by
  intro m d hmd i x hx
  let A := (fderiv ℝ i x).adjoint.toLinearMap
  have hn : ¬ Function.Injective A := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    simp [Space] at hd
    exact hmd.not_ge hd
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨a - b, ?_, show A (a - b) = 0 by rw [map_sub, hab, sub_self]⟩
  rw [(diracWavefront d).2]
  exact ⟨hx, sub_ne_zero.mpr hne⟩

private lemma translated_test (ρ : TestSpace ℝ (Ambient d)) {ε : ℝ} (hε : 0 < ε)
    (x : Space d) : ∃ ψ : TestSpace ℂ (Ambient d),
      (∀ y, ψ y = (scaledKernel (𝕜 := ℝ) ρ ε (x - y) : ℂ)) ∧
      pointMass ℂ (Ambient d) 0 ψ = (scaledKernel (𝕜 := ℝ) ρ ε x : ℂ) := by
  let f := fun y => scaledKernel (𝕜 := ℝ) ρ ε (x - y)
  have hc : ContDiff ℝ ∞ f := by
    have hr : ContDiff ℝ ∞ ρ := ρ.contDiff
    unfold f scaledKernel
    have ha : ContDiff ℝ ∞ (fun y : Space d => ε⁻¹ • (x - y)) := by fun_prop
    simp only [smul_eq_mul]
    exact contDiff_const.mul (hr.comp ha)
  have hs : HasCompactSupport f := by
    have hK : IsCompact (tsupport ρ) := ρ.hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (hK.image (show Continuous (fun z => x - ε • z) by fun_prop))
    intro y hy
    refine ⟨ε⁻¹ • (x - y), subset_tsupport ρ ?_, ?_⟩
    · intro hz
      apply hy
      simp [f, scaledKernel, hz]
    · simp only [smul_inv_smul₀ hε.ne', sub_sub_cancel]
  let g : TestSpace ℝ (Ambient d) := ⟨f, hc, hs, Set.subset_univ _⟩
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM g, fun _ => rfl, ?_⟩
  change (f 0 : ℂ) = _
  simp only [f, sub_zero]

private lemma square_pos (ρ : TestSpace ℝ (Ambient d)) (hρ : (∫ z, ρ z) = 1) :
    0 < ∫ z, ρ z ^ 2 := by
  have hn : ∃ z, ρ z ≠ 0 := by
    by_contra! h
    simp [h] at hρ
  obtain ⟨z, hz⟩ := hn
  apply (ρ.contDiff.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    _ (fun t => sq_nonneg (ρ t)) (pow_ne_zero 2 hz)
  simp only [sq]
  exact ρ.hasCompactSupport.mul_right (f' := ⇑ρ)

private lemma square_integral (ρ : TestSpace ℝ (Ambient d)) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, scaledKernel (𝕜 := ℝ) ρ ε x ^ 2) = (ε ^ d)⁻¹ * ∫ z, ρ z ^ 2 := by
  simp only [scaledKernel, smul_eq_mul, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z => ρ z ^ 2) hε.le]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp

private lemma square_pairing (ρ : TestSpace ℝ (Ambient d)) (φ : TestSpace ℂ (Ambient d))
    (hφ : ∀ᶠ x in 𝓝 0, φ x = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ x, (scaledKernel (𝕜 := ℝ) ρ ε x : ℂ) ^ 2 * φ x) =
      (((ε ^ d)⁻¹ * ∫ z, ρ z ^ 2 : ℝ) : ℂ) := by
  have hK : IsCompact (tsupport ρ) := ρ.hasCompactSupport
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hφ
  have ht : Tendsto (fun ε : ℝ => ε * R) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.mul_const R
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hr)] with ε hε he
  change 0 < ε at hε
  rw [← square_integral ρ hε, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hz : ρ (ε⁻¹ • x) = 0
  · simp [scaledKernel, hz]
  have hx : dist x 0 < r := by
    rw [dist_zero_right]
    calc
      ‖x‖ = ‖ε • (ε⁻¹ • x)‖ := by rw [smul_inv_smul₀ hε.ne']
      _ = ε * ‖ε⁻¹ • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      _ ≤ ε * R := mul_le_mul_of_nonneg_left (hR _ (subset_tsupport ρ hz)) hε.le
      _ < r := he
  rw [hball hx, mul_one, Complex.ofReal_pow]

theorem diracSquares : Expected.diracSquares := by
  intro d hd ρ hρ
  have hp := square_pos ρ hρ
  have hdiv (φ : TestSpace ℂ (Ambient d)) (hφ : ∀ᶠ x in 𝓝 0, φ x = 1) :
      Tendsto (fun ε => (∫ x, (scaledKernel (𝕜 := ℝ) ρ ε x : ℂ) ^ 2 * φ x).re)
        (𝓝[>] 0) atTop := by
    have ht := ((tendsto_pow_atTop hd.ne').comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).atTop_mul_const hp
    apply ht.congr'
    filter_upwards [square_pairing ρ φ hφ] with ε he
    simp only [he, Complex.ofReal_re, Function.comp_apply, inv_pow]
  refine ⟨fun ε hε => translated_test ρ hε, hp,
    fun φ hφ => ⟨square_pairing ρ φ hφ, hdiv φ hφ⟩, ?_⟩
  rintro ⟨T,hT⟩
  obtain ⟨φ,U,hU,hφ⟩ := exists_unit_cutoff d ℂ
  have hnear : ∀ᶠ x in 𝓝 0, φ x = 1 := by
    filter_upwards [U.isOpen.mem_nhds (hU (mem_closedBall_self zero_le_one))] with x hx
    exact hφ x hx
  exact not_tendsto_nhds_of_tendsto_atTop (hdiv φ hnear) (T φ).re
    (Complex.continuous_re.continuousAt.tendsto.comp (hT φ))

end JointAnalysis.AN11
