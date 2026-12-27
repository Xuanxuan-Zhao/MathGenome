import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RieszControl
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Tests
import MathGenome.Internal.FourierSobolev.P102.U4.TestSpace
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

noncomputable section
open P102.U4 MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace JointAnalysis.AN11
variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {v : Space d → 𝕜}

lemma orderSum_nonneg (m : ℕ) (v : Space d → 𝕜) (x : Space d) :
    0 ≤ orderSum m v x := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma orderSum_cont (m : ℕ) (hv : ContDiff ℝ ∞ v) :
    Continuous (orderSum m v) := by
  unfold orderSum
  exact continuous_finsetSum _ fun α _ => (partialWord_contDiff hv _).continuous.norm

lemma ray_bound (m : ℕ) (hv : ContDiff ℝ ∞ v) (x u : Space d) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖iteratedDeriv m (fun r : ℝ => v (x + r • u)) t‖ ≤
      (d : ℝ)^m * orderSum m v (x + t • u) := by
  let L : ℝ →L[ℝ] Space d := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have h : ContDiff ℝ ∞ (fun z => v (x + z)) := hv.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change ‖iteratedFDeriv ℝ m ((fun z => v (x + z)) ∘ L) t _‖ ≤ _
  rw [L.iteratedFDeriv_comp_right h t (by simp), iteratedFDeriv_comp_add_left]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  refine le_trans ((iteratedFDeriv ℝ m v (x + t • u)).le_opNorm (fun _ => u)) ?_
  simp only [hu, Finset.prod_const_one, mul_one]
  apply operatorNormBound d m 𝕜 _ _ (orderSum_nonneg _ _ _)
  intro a
  rw [← multiPartial_ofFn hv]
  let α : Sym (Fin d) m := ⟨List.ofFn a, by simp⟩
  exact Finset.single_le_sum (f := fun β : Sym (Fin d) m =>
    ‖multiPartial v β.toMultiset (x + t • u)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ α)

lemma orderSum_compact (m : ℕ) (hc : HasCompactSupport v) :
    HasCompactSupport (orderSum m v) := by
  have h (l : List (Fin d)) : tsupport (partialWord v l) ⊆ tsupport v := by
    induction l with
    | nil => exact Subset.rfl
    | cons i l ih =>
      exact (tsupport_comp_subset (g := fun L : Space d →L[ℝ] 𝕜 =>
        L (coordinateVector d i)) rfl (fderiv ℝ (partialWord v l))).trans
          ((tsupport_fderiv_subset ℝ).trans ih)
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro α _
  exact norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport (fun H => hn (h _ H)))

lemma taylor_bound (n : ℕ) {g : ℝ → 𝕜} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {B : ℝ → ℝ} (hb : IntegrableOn B (Ioi 0))
    (h : ∀ t : ℝ, 0 < t → t^n * ‖iteratedDeriv (n+1) g t‖ ≤ B t) :
    ‖g 0‖ ≤ ∫ t in Ioi 0, B t := by
  obtain ⟨M,hM⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨R,hR⟩ := exists_gt (max 0 M)
  have hr0 : 0 < R := (le_max_left _ _).trans_lt hR
  have he : g =ᶠ[𝓝 R] fun _ => 0 := by
    filter_upwards [lt_mem_nhds ((le_max_right _ _).trans_lt hR)] with t ht
    exact image_eq_zero_of_notMem_tsupport fun H =>
      (not_le.mpr ht) ((le_abs_self t).trans (hM t H))
  have hu : UniqueDiffOn ℝ (uIcc R 0) := uniqueDiffOn_uIcc hr0.ne'
  have ht := taylor_integral_remainder (x₀ := R) (x := 0) (n := n)
    (hg.of_le (by simp)).contDiffOn
  have hz : taylorWithinEval g n (uIcc R 0) R 0 = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.of_le (by simp)).contDiffAt
      left_mem_uIcc, he.iteratedDeriv_eq k, iteratedDeriv_const]
    simp
  rw [hz, sub_zero, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hr0.le] at ht
  have hp (t : ℝ) (ht : 0 < t) : 0 ≤ B t :=
    (mul_nonneg (pow_nonneg ht.le _) (norm_nonneg _)).trans (h t ht)
  rw [ht, norm_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (setIntegral_mono_set hb
    (ae_restrict_of_forall_mem measurableSet_Ioi hp) (Eventually.of_forall
      (show Ioc 0 R ⊆ Ioi 0 from fun _ ht => ht.1)))
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hb.mono_set Ioc_subset_Ioi_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ uIcc R 0 := by rw [uIcc_comm, uIcc_of_le hr0.le]; exact Ioc_subset_Icc_self ht
  rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.of_le (by simp)).contDiffAt ht',
    norm_smul, norm_div, norm_pow, zero_sub, norm_neg, Real.norm_of_nonneg ht.1.le,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (div_le_self (pow_nonneg ht.1.le _)
    (by exact_mod_cast Nat.factorial_pos n)) (norm_nonneg _)).trans (h t ht.1)

private lemma polar_lower [NeZero d] (F : Space d → ℝ) (hi : Integrable F)
    (b : ℝ) (h : ∀ u : Space d, ‖u‖ = 1 →
      b ≤ ∫ t in Ioi (0 : ℝ), t^(d-1) * F (t • u)) :
    (volume : Measure (Space d)).toSphere.real univ * b ≤ ∫ z, F z := by
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let G := fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => F (e.symm p).val
  have hG : G ∘ e = fun z => F z.val := by ext z; simp [G]
  have hm := μ.measurePreserving_homeomorphUnitSphereProd
  have hiG := (hm.integrable_comp_emb e.measurableEmbedding (g := G)).mp (by
    rw [hG]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hi.integrableOn)
  have heq : (∫ z, F z ∂μ) =
      ∫ p, G p ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ (Space d) - 1)) := by
    rw [← hm.integral_comp e.measurableEmbedding]
    simp only [G, show homeomorphUnitSphereProd (Space d) = e from rfl,
      Homeomorph.symm_apply_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  change μ.toSphere.real univ * b ≤ ∫ z, F z ∂μ
  rw [heq, integral_prod _ hiG, ← smul_eq_mul, ← integral_const]
  apply integral_mono (integrable_const _) hiG.integral_prod_left
  intro u
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  refine (h u.val hu).trans_eq ?_
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hg : (fun t : Ioi (0 : ℝ) => G (u,t)) = fun t => F (t.val • u.val) := by
    ext t
    simp [G, e, homeomorphUnitSphereProd, homeomorphSphereProd_symm_apply_coe]
  dsimp only
  rw [hg, hdim]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ (d - 1)) • F (a • u.val)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ha.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma ray_integral (n : ℕ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (x u : Space d) (hu : ‖u‖ = 1) :
    ‖v x‖ ≤ (d : ℝ)^(n+1) * ∫ t in Ioi (0 : ℝ),
      t^n * orderSum (n+1) v (x + t • u) := by
  let L := fun t : ℝ => x + t • u
  have hi : Isometry L := by
    rw [isometry_iff_dist_eq]
    intro a b
    simp [L, dist_eq_norm, ← sub_smul, norm_smul, hu]
  have hl : ContDiff ℝ ∞ L := by unfold L; fun_prop
  let A := orderSum (n+1) v
  have hA : Continuous A := orderSum_cont _ hv
  have hC : HasCompactSupport (A ∘ L) :=
    (orderSum_compact _ hc).comp_isClosedEmbedding hi.isClosedEmbedding
  let B := fun t : ℝ => (d : ℝ)^(n+1) * (t^n * A (L t))
  have hB : Integrable B := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold B; fun_prop
    · exact hC.mul_left.mul_left
  have ht := taylor_bound n (hv.comp hl) (hc.comp_isClosedEmbedding hi.isClosedEmbedding)
    hB.integrableOn (by
      intro t ht
      dsimp [B]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ray_bound _ hv x u hu t) (pow_nonneg ht.le _))
  rw [← integral_const_mul]
  simpa only [Function.comp_apply, L, zero_smul, add_zero] using ht

theorem rieszControl : Expected.rieszControl := by
  intro d m hm hmd
  cases m with
  | zero => omega
  | succ n =>
    have hd : 1 ≤ d := by omega
    have : NeZero d := ⟨by omega⟩
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    let S := (volume : Measure (Space d)).toSphere.real univ
    have hs : 0 < S := by
      unfold S
      rw [Measure.real]
      exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _)
    have hd' : 0 < (d : ℝ) := by positivity
    let D := (d : ℝ)^(n+1)
    have hD : 0 < D := by unfold D; positivity
    refine ⟨D / S, div_pos hD hs, ?_⟩
    intro 𝕜 _ v hv hc x
    let a : ℝ := ((n+1 : ℕ) : ℝ) - d
    let F := fun z : Space d => ‖z‖ ^ a * orderSum (n+1) v (x + z)
    have hk : LocallyIntegrable (fun z : Space d => ‖z‖ ^ a) volume := by
      apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := -a)
        (by rw [hdim]; exact hd)
      · rw [hdim]; unfold a; push_cast; linarith
      · filter_upwards with z
        simp [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) a)]
      · exact (measurable_norm.pow_const a).aestronglyMeasurable
    have hi : Integrable F := by
      exact hk.integrable_smul_right_of_hasCompactSupport
        ((orderSum_cont (n+1) hv).comp (continuous_const.add continuous_id))
        ((orderSum_compact _ hc).comp_homeomorph (Homeomorph.addLeft x))
    have hp : S * (‖v x‖ / D) ≤ ∫ z, F z := by
      apply polar_lower F hi
      intro u hu
      apply (div_le_iff₀' hD).mpr
      refine (ray_integral n hv hc x u hu).trans_eq ?_
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      dsimp only [F]
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht0.le, ← mul_assoc,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add ht0]
      have he : ((d-1 : ℕ) : ℝ) + a = n := by
        unfold a
        rw [Nat.cast_sub hd]
        push_cast
        ring
      rw [he]
    rw [← integral_add_left_eq_self (fun y => ‖x - y‖ ^ a * orderSum (n+1) v y) x]
    simp only [sub_add_cancel_left, norm_neg]
    change ‖v x‖ ≤ D / S * ∫ z, F z
    rw [div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm _ S]
    rw [← mul_div_assoc, div_le_iff₀' hD] at hp
    exact hp

end JointAnalysis.AN11
