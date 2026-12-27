import Mathlib.Analysis.Calculus.TangentCone.Real
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_01
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open P102.U4 MeasureTheory Set Filter Topology
namespace JointAnalysis.AN11.C02_07
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

private lemma first_cont : Continuous (fun x : Space (n+1) => x 0) := by fun_prop

@[simp] private lemma point_zero (t : ℝ) (y : Fin n → ℝ) : point t y 0 = t := by
  simp [point]

private lemma inside {x : Space (n+1)} (hx : 0 < x 0) : half n ∈ 𝓝 x :=
  first_cont.continuousAt.preimage_mem_nhds (Ici_mem_nhds hx)

private lemma unique_half : UniqueDiffOn ℝ (half n) := by
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge (f := fun x : Space (n+1) => x 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  exact ⟨point 1 0, mem_interior_iff_mem_nhds.mpr (inside (by simp))⟩

private lemma local_ext {f : Space (n+1) → 𝕜} (hf : ContinuousOn f (half n)) :
    LocallyIntegrable (extend f) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  apply (integrableOn_indicator_iff
    (isOpen_lt continuous_const first_cont).measurableSet.nullMeasurableSet).mpr
  have hc : IsClosed (half n) := isClosed_le continuous_const first_cont
  exact ((hf.mono inter_subset_left).integrableOn_compact
    (hK.inter_left hc)).mono_set (fun x hx => ⟨le_of_lt (show 0 < x 0 from hx.1), hx.2⟩)

private lemma line (t : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun s => point s y) (coordinateVector (n+1) 0) t := by
  have e : (fun s => point s y) =
      fun s : ℝ => s • coordinateVector (n+1) 0 + point 0 y := by
    funext s
    ext i
    cases i using Fin.cases <;> simp [point, coordinateVector]
  rw [e]
  simpa using (((hasDerivAt_id' t).smul_const (coordinateVector (n+1) 0)).add_const (point 0 y))

private lemma slices {g : Space (n+1) → 𝕜} (hg : Integrable (extend g))
    (b : (Fin n → ℝ) → 𝕜)
    (h : ∀ y, IntegrableOn (fun t => g (point t y)) (Ioi 0) →
      (∫ t in Ioi (0 : ℝ), g (point t y)) = b y) :
    (∫ x, extend g x) = ∫ y, b y := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))).symm
  have hi := mp.integrable_comp_of_integrable hg
  rw [← mp.integral_comp' (extend g)]
  refine (integral_prod_symm _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with y hy
  have e : (fun t => extend g (point t y)) =
      (Ioi 0).indicator (fun t => g (point t y)) := by
    funext t
    simp [extend, indicator]
  simp only [Function.comp_apply, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq] at hy ⊢
  change Integrable (fun t => extend g (point t y)) at hy
  change (∫ t, extend g (point t y)) = _
  rw [e, integral_indicator measurableSet_Ioi]
  rw [e, integrable_indicator_iff measurableSet_Ioi] at hy
  exact h y hy

private lemma parts {f : Space (n+1) → 𝕜} (hf : ContDiffOn ℝ 1 f (half n))
    (φ ψ : TestSpace 𝕜 (⊤ : TopologicalSpace.Opens (Space (n+1))))
    (hψ : ∀ x, ψ x = fderiv ℝ φ x (coordinateVector (n+1) 0))
    (hi : Integrable (extend (fun x => normal f x * φ x + f x * ψ x))) :
    (∫ x, extend (fun x => normal f x * φ x + f x * ψ x) x) =
      ∫ y, -(f (point 0 y) * φ (point 0 y)) := by
  apply slices hi
  intro y hy
  rw [← zero_sub]
  apply integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun t => f (point t y) * φ (point t y)) _ _ hy
  · obtain ⟨R, hR⟩ := (show IsCompact (tsupport φ) from φ.hasCompactSupport).bddAbove_image
      first_cont.continuousOn
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with t ht
    have hz : φ (point t y) = 0 := by
      by_contra hne
      exact ht.not_ge (by simpa using hR (mem_image_of_mem _
        (subset_tsupport φ (show point t y ∈ Function.support φ from hne))))
    simp [hz]
  · have hc : ContinuousOn (fun t => point t y) (Ici 0) :=
      fun t _ => (line t y).continuousAt.continuousWithinAt
    apply ContinuousWithinAt.mul
    · exact (hf.continuousOn.comp hc (by intro t ht; simpa [half] using ht)) 0 self_mem_Ici
    · exact (φ.continuous.comp_continuousOn hc) 0 self_mem_Ici
  · intro t ht
    have hm : half n ∈ 𝓝 (point t y) := inside (by simpa using ht)
    have hd := ((hf.differentiableOn one_ne_zero _ (mem_of_mem_nhds hm)).hasFDerivWithinAt.hasFDerivAt hm).comp_hasDerivAt t (line t y)
    rw [hψ]
    exact hd.mul (((φ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (line t y))

theorem jump : Expected.jump := by
  intro n 𝕜 _ f hf φ
  have lf := local_ext hf.continuousOn
  have ln : LocallyIntegrable (extend (normal f)) volume :=
    local_ext ((hf.continuousOn_fderivWithin unique_half le_rfl).clm_apply continuousOn_const)
  obtain ⟨ψ, hψ, hd⟩ := C02_01.differentiation.1 _ 𝕜 ⊤ {0}
    (regularDistribution ⊤ (extend f)) φ
  simp [multiPartial, partialWord] at hψ
  have i₁ : Integrable (fun x => extend (normal f) x * φ x) :=
    ln.integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have i₂ : Integrable (fun x => extend f x * ψ x) :=
    lf.integrable_smul_right_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport
  have e : extend (fun x => normal f x * φ x + f x * ψ x) =
      fun x => extend (normal f) x * φ x + extend f x * ψ x := by
    funext x
    by_cases hx : 0 < x 0 <;> simp [extend, indicator, hx]
  have hp := parts hf φ ψ hψ (by rw [e]; exact i₁.add i₂)
  rw [e, integral_add i₁ i₂, integral_neg] at hp
  rw [hd, C02_01.regularEmbedding.1 _ 𝕜 ⊤ _ (lf.locallyIntegrableOn _) ψ,
    C02_01.regularEmbedding.1 _ 𝕜 ⊤ _ (ln.locallyIntegrableOn _) φ]
  simp only [Multiset.card_singleton, pow_one, neg_one_mul, TopologicalSpace.Opens.coe_top,
    setIntegral_univ]
  rw [← neg_eq_iff_eq_neg.mpr hp]
  abel

theorem step : Expected.step := by
  intro n 𝕜 _ φ
  have h := jump n 𝕜 (fun _ => 1) contDiffOn_const φ
  have hz : extend (normal (fun _ : Space (n+1) => (1 : 𝕜))) = 0 := by
    funext x
    simp [extend, indicator, normal]
  rw [hz, C02_01.regularEmbedding.1 _ 𝕜 ⊤ _ (by exact continuous_zero.locallyIntegrable.locallyIntegrableOn _) φ] at h
  simpa using h

end JointAnalysis.AN11.C02_07
