import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.HigherDifferenceCharacterization
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BesovToHigherDifferences
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.HigherDifferencesToBesov
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open HigherDifference (EuclideanLp continuousNorm difference translate modulus
  weightedModulus scaleMeasure dyadicNorm dyadicRadius dyadicSample)

noncomputable section

abbrev boundedContinuousToLp := @Specs.FourierAN06.Scales.boundedContinuousToLp
abbrev holderSeminorm := @Specs.FourierAN06.Scales.holderSeminorm
abbrev holderNorm := @Specs.FourierAN06.Scales.holderNorm

private theorem regularLp_inj {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (Tempered.regularLp (d := d) (p := p)) :=
  AN06.Fourier.Tempered.regularLp_injective

/-- The two estimates identify the finite Besov space with regular Lebesgue classes. -/
theorem higherDifference_characterization :
    Specs.FourierAN06.Scales.higherDifferenceCharacterizationType := by
  intro d hd r p q hp hq m s hm hs hsm
  obtain ⟨A, hA, hAfin, hBesov⟩ :=
    @HigherDifference.besovNorm_le_continuousNorm d hd r m s p q hp hm hs hsm hq.out
  obtain ⟨B, hB, hBfin, hDiff⟩ :=
    @besov_to_higherDifferences d hd r p q hp hq m s hm hs hsm
  refine ⟨A, B, zero_lt_one.trans_le hA, hAfin, hB, hBfin, ?_, ?_⟩
  · intro f
    refine ⟨hBesov f, ?_⟩
    by_cases hfin : inhomogeneousBesovNorm r s p q (Tempered.regularLp f) < ∞
    · obtain ⟨g, _, _, _, _, _, hu, hbound⟩ := hDiff (Tempered.regularLp f) hfin
      simpa only [hu f rfl] using hbound
    · have ht := top_le_iff.mp (le_of_not_gt hfin)
      change continuousNorm m s q f ≤ B * inhomogeneousBesovNorm r s p q (Tempered.regularLp f)
      rw [ht, ENNReal.mul_top hB.ne']
      exact le_top
  · intro T
    change inhomogeneousBesovNorm r s p q T < ∞ ↔ _
    constructor
    · intro hT
      obtain ⟨f, _, _, _, _, hf, hu, hbound⟩ := hDiff T hT
      exact ⟨f, ⟨hf, hbound.trans_lt (ENNReal.mul_lt_top hBfin hT)⟩, fun u hu' => hu u hu'.1⟩
    · rintro ⟨f, ⟨hf, hfin⟩, _⟩
      rw [← hf]
      exact (hBesov f).trans_lt (ENNReal.mul_lt_top hAfin hfin)

private theorem coe_boundedContinuousToLp_ae {d : ℕ} (F : Euclidean d →ᵇ ℂ) :
    (boundedContinuousToLp F : Euclidean d → ℂ) =ᵐ[volume] F :=
  (F.memLp_top (μ := volume)).coeFn_toLp

private theorem eLpNorm_top_eq_iSup_of_continuous {d : ℕ} {u : Euclidean d → ℂ}
    (hu : Continuous u) :
    eLpNorm u ∞ volume = ⨆ x, ‖u x‖ₑ := by
  rw [eLpNorm_exponent_top hu.aestronglyMeasurable]
  exact (iSup_eq_essSup fun {x a} h =>
    (isOpen_lt continuous_const hu.enorm).measure_ne_zero volume ⟨x, h⟩).symm

private theorem enorm_boundedContinuousToLp {d : ℕ} (F : Euclidean d →ᵇ ℂ) :
    ‖boundedContinuousToLp F‖ₑ = ‖F‖ₑ := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (coe_boundedContinuousToLp_ae F),
    eLpNorm_top_eq_iSup_of_continuous F.continuous, BoundedContinuousFunction.enorm_eq_iSup_enorm]

private theorem boundedContinuousDistribution_injective {d : ℕ} :
    Function.Injective fun F : Euclidean d →ᵇ ℂ => Tempered.regularLp (boundedContinuousToLp F) := by
  intro F G h
  have hLp := regularLp_inj h
  apply BoundedContinuousFunction.ext
  exact congrFun (Measure.eq_of_ae_eq
    ((coe_boundedContinuousToLp_ae F).symm.trans (hLp ▸ coe_boundedContinuousToLp_ae G))
    F.continuous G.continuous)

private theorem firstDifference_ae {d : ℕ} (F : Euclidean d →ᵇ ℂ) (h : Euclidean d) :
    (difference 1 h (boundedContinuousToLp F) : Euclidean d → ℂ) =ᵐ[volume]
      fun x => F (x + h) - F x := by
  change (((translate h - 1) ^ (1 : ℕ)) (boundedContinuousToLp F) : Euclidean d → ℂ) =ᵐ[volume] _
  rw [pow_one, LinearMap.sub_apply, Module.End.one_apply]
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
    (coe_boundedContinuousToLp_ae F)
  filter_upwards [Lp.coeFn_sub (translate h (boundedContinuousToLp F)) (boundedContinuousToLp F),
    HigherDifference.translate_ae h (boundedContinuousToLp F),
    coe_boundedContinuousToLp_ae F, hshift] with x hsub htrans hF hshift
  change boundedContinuousToLp F (x + h) = F (x + h) at hshift
  simpa only [Pi.sub_apply, htrans, Function.comp_apply, hF, hshift] using hsub

private theorem enorm_firstDifference {d : ℕ} (F : Euclidean d →ᵇ ℂ) (h : Euclidean d) :
    ‖difference 1 h (boundedContinuousToLp F)‖ₑ = ⨆ x, ‖F (x + h) - F x‖ₑ := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (firstDifference_ae F h)]
  exact eLpNorm_top_eq_iSup_of_continuous
    ((F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous)


private def boundedContinuousLpLinearIsometry (d : ℕ) :
    (Euclidean d →ᵇ ℂ) →ₗᵢ[ℂ] EuclideanLp d ∞ where
  toFun := boundedContinuousToLp
  map_add' F G := MemLp.toLp_add (F.memLp_top (μ := volume)) (G.memLp_top (μ := volume))
  map_smul' c F := MemLp.toLp_const_smul c (F.memLp_top (μ := volume))
  norm_map' F := by
    change ‖boundedContinuousToLp F‖ = ‖F‖
    simpa only [toReal_enorm] using congrArg ENNReal.toReal (enorm_boundedContinuousToLp F)

private theorem boundedContinuous_reconstruction {d : ℕ} {r : InhomogeneousResolution d}
    {T : Tempered.Distribution d} {f : EuclideanLp d ∞} {g : ℕ → EuclideanLp d ∞}
    (hgae : ∀ j, (g j : Euclidean d → ℂ) =ᵐ[volume] inhomogeneousBlockFun r j T)
    (hgs : Summable fun j => ‖g j‖) (hsum : HasSum g f) :
    ∃ F : Euclidean d →ᵇ ℂ, boundedContinuousToLp F = f := by
  let u (j : ℕ) := inhomogeneousBlockFun r j T
  have hu (j : ℕ) : Continuous (u j) :=
    (blockFun_temperate (InhomogeneousResolution.symbol r j) T).1.continuous
  have hub (j : ℕ) (x : Euclidean d) : ‖u j x‖ ≤ ‖g j‖ := by
    have h : ‖u j x‖ₑ ≤ ‖g j‖ₑ := calc
      _ ≤ ⨆ y, ‖u j y‖ₑ := le_iSup (fun y => ‖u j y‖ₑ) x
      _ = eLpNorm (u j) ∞ volume := (eLpNorm_top_eq_iSup_of_continuous (hu j)).symm
      _ = ‖g j‖ₑ := by
        rw [Lp.enorm_def]
        exact (eLpNorm_congr_ae (hgae j)).symm
    simpa only [toReal_enorm] using ENNReal.toReal_mono enorm_ne_top h
  let b (j : ℕ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (u j) (hu j) ‖g j‖ (hub j)
  have hb (j : ℕ) : boundedContinuousToLp (b j) = g j :=
    Lp.ext ((coe_boundedContinuousToLp_ae (b j)).trans (hgae j).symm)
  have hbs : Summable fun j => ‖b j‖ :=
    hgs.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hu j) (norm_nonneg _) (hub j)
  let F : Euclidean d →ᵇ ℂ := ∑' j, b j
  have hF : HasSum b F := hbs.of_norm.hasSum
  have hF' : HasSum (fun j => boundedContinuousToLp (b j)) (boundedContinuousToLp F) :=
    hF.mapL (boundedContinuousLpLinearIsometry d).toContinuousLinearMap
  simp only [hb] at hF'
  exact ⟨F, hF'.unique hsum⟩

private theorem ofReal_rpow_mul_neg {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ENNReal.ofReal (t ^ s) * ENNReal.ofReal (t ^ (-s)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one]

private theorem enorm_sub_le_holder {d : ℕ} (s : ℝ) (F : Euclidean d →ᵇ ℂ)
    (x y : Euclidean d) :
    ‖F x - F y‖ₑ ≤ holderSeminorm s F * ENNReal.ofReal (dist x y ^ s) := by
  by_cases h : x = y
  · simp [h]
  · have hden : ENNReal.ofReal (dist x y ^ s) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (dist_pos.mpr h) _)).ne'
    apply (ENNReal.div_le_iff hden ENNReal.ofReal_ne_top).mp
    exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h le_rfl))

private theorem continuousNorm_le_holderNorm {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (F : Euclidean d →ᵇ ℂ) :
    continuousNorm 1 s ∞ (boundedContinuousToLp F) ≤ holderNorm s F := by
  let f := boundedContinuousToLp F
  have hsupp : ∀ᵐ t ∂scaleMeasure, t ∈ Ioo (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  change ‖f‖ₑ + eLpNorm (weightedModulus 1 s f) ∞ scaleMeasure ≤
    ‖F‖ₑ + holderSeminorm s F
  rw [enorm_boundedContinuousToLp]
  apply add_le_add le_rfl
  rw [eLpNorm_exponent_top (HigherDifference.weightedModulus_measurable 1 s f).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [hsupp] with t ht
  have hmod : modulus 1 f t ≤ holderSeminorm s F * ENNReal.ofReal (t ^ s) := by
    refine iSup_le fun h => iSup_le fun hh => ?_
    rw [enorm_firstDifference]
    refine iSup_le fun x => (enorm_sub_le_holder s F (x + h) x).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hh hs)) _
  change ENNReal.ofReal (t ^ (-s)) * modulus 1 f t ≤ holderSeminorm s F
  calc
    _ ≤ ENNReal.ofReal (t ^ (-s)) * (holderSeminorm s F * ENNReal.ofReal (t ^ s)) :=
      mul_le_mul_right hmod _
    _ = holderSeminorm s F := by
      rw [mul_comm (holderSeminorm s F), ← mul_assoc, mul_comm (ENNReal.ofReal (t ^ (-s))),
        ofReal_rpow_mul_neg ht.1, one_mul]

open private dyadicInterval dyadicRadius_succ iUnion_dyadicInterval
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.HigherDifferenceNorm

private theorem holder_ratio_le_dyadicNorm {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (F : Euclidean d →ᵇ ℂ) (x y : Euclidean d) (hxy : x ≠ y) (hshort : dist x y ≤ 1) :
    ‖F x - F y‖ₑ / ENNReal.ofReal (dist x y ^ s) ≤
      ENNReal.ofReal ((2 : ℝ) ^ s) * dyadicNorm 1 s ∞ (boundedContinuousToLp F) := by
  let f := boundedContinuousToLp F
  let δ := dist x y
  have hδ : 0 < δ := dist_pos.mpr hxy
  have hmem : δ ∈ ⋃ k, dyadicInterval k :=
    iUnion_dyadicInterval.symm ▸ (show δ ∈ Ioc (0 : ℝ) 1 from ⟨hδ, hshort⟩)
  obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
  let t := dyadicRadius k
  have hkt : t ≤ 2 * δ := by
    have h := hk.1
    rw [dyadicRadius_succ] at h
    dsimp [t]
    linarith
  have ht : 0 < t := hδ.trans_le hk.2
  have hscale : ‖F x - F y‖ₑ ≤ modulus 1 f t := by
    have hh : ‖x - y‖ ≤ t := by rw [← dist_eq_norm]; exact hk.2
    have hle : ‖difference 1 (x - y) f‖ₑ ≤ modulus 1 f t :=
      le_iSup_of_le (x - y) (le_iSup_of_le hh le_rfl)
    rw [enorm_firstDifference] at hle
    have hpoint := le_iSup (fun z => ‖F (z + (x - y)) - F z‖ₑ) y
    rw [show y + (x - y) = x by abel] at hpoint
    exact hpoint.trans hle
  have hsample : dyadicSample 1 s f k ≤ dyadicNorm 1 s ∞ f := by
    have h := enorm_le_eLpNorm_count (dyadicSample 1 s f) k ENNReal.top_ne_zero
    exact (by simpa only [enorm_eq_self] using h :
      dyadicSample 1 s f k ≤ eLpNorm (dyadicSample 1 s f) ∞ Measure.count).trans le_add_self
  rw [HigherDifference.dyadicSample_eq_weightedModulus] at hsample
  have hweighted : ENNReal.ofReal (t ^ (-s)) * ‖F x - F y‖ₑ ≤ dyadicNorm 1 s ∞ f :=
    (mul_le_mul_right hscale _).trans hsample
  have hnorm : ‖F x - F y‖ₑ ≤ ENNReal.ofReal (t ^ s) * dyadicNorm 1 s ∞ f := by
    simpa only [← mul_assoc, ofReal_rpow_mul_neg ht, one_mul] using
      mul_le_mul_right hweighted (ENNReal.ofReal (t ^ s))
  have hpow : ENNReal.ofReal (t ^ s) ≤
      ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (δ ^ s) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ← Real.mul_rpow (by norm_num) hδ.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le hkt hs)
  apply ENNReal.div_le_of_le_mul
  exact hnorm.trans ((mul_le_mul_left hpow _).trans_eq (mul_right_comm _ _ _))

private theorem holder_ratio_le_of_one_le_dist {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (F : Euclidean d →ᵇ ℂ) (x y : Euclidean d) (h : 1 ≤ dist x y) :
    ‖F x - F y‖ₑ / ENNReal.ofReal (dist x y ^ s) ≤ 2 * ‖F‖ₑ := by
  have hden : 1 ≤ ENNReal.ofReal (dist x y ^ s) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow h hs)
  have hpoint (z) : ‖F z‖ₑ ≤ ‖F‖ₑ := by
    rw [BoundedContinuousFunction.enorm_eq_iSup_enorm]
    exact le_iSup (fun w => ‖F w‖ₑ) z
  apply ENNReal.div_le_of_le_mul
  calc
    ‖F x - F y‖ₑ ≤ ‖F x‖ₑ + ‖F y‖ₑ := enorm_sub_le
    _ ≤ 2 * ‖F‖ₑ := by rw [two_mul]; exact add_le_add (hpoint x) (hpoint y)
    _ ≤ 2 * ‖F‖ₑ * ENNReal.ofReal (dist x y ^ s) := le_mul_of_one_le_right' hden

private theorem holderNorm_le_continuousNorm {d : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ F : Euclidean d →ᵇ ℂ,
      holderNorm s F ≤ C * continuousNorm 1 s ∞ (boundedContinuousToLp F) := by
  obtain ⟨D, hD, hDfin, hcompare⟩ :=
    HigherDifference.norm_comparison 1 s ∞ Nat.one_pos hs (by simpa using hs') le_top
  let K := ENNReal.ofReal ((2 : ℝ) ^ s) + 2
  have hKfin : K < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, by norm_num⟩
  refine ⟨(1 + K) * D, ENNReal.mul_pos (by simp) (zero_lt_one.trans_le hD).ne',
    ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hKfin⟩) hDfin, ?_⟩
  intro F
  let f := boundedContinuousToLp F
  let N := dyadicNorm 1 s ∞ f
  have hf : ‖F‖ₑ ≤ N := by
    rw [← enorm_boundedContinuousToLp]
    exact le_self_add
  have hH : holderSeminorm s F ≤ K * N := by
    refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
    by_cases h : dist x y ≤ 1
    · exact (holder_ratio_le_dyadicNorm hs.le F x y hxy h).trans (mul_le_mul_left le_self_add N)
    · exact (holder_ratio_le_of_one_le_dist hs.le F x y (le_of_lt (lt_of_not_ge h))).trans
        ((mul_le_mul_right hf 2).trans (mul_le_mul_left le_add_self N))
  change ‖F‖ₑ + holderSeminorm s F ≤ _
  calc
    _ ≤ N + K * N := add_le_add hf hH
    _ = (1 + K) * N := by simpa only [one_mul] using (add_mul (1 : ℝ≥0∞) K N).symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_right (hcompare f).2 _

/-- The positive, subunit smoothness endpoint is the space of bounded Hölder functions. -/
theorem holder_characterization : Specs.FourierAN06.Scales.holderCharacterizationType := by
  intro d hd r s hs hs'
  obtain ⟨A, B, hA, hAfin, hB, hBfin, hnorm, _⟩ :=
    @higherDifference_characterization d hd r ∞ ∞ ⟨le_top⟩ ⟨le_top⟩
      1 s Nat.one_pos hs (by simpa using hs')
  obtain ⟨C, hC, hCfin, hholder⟩ := holderNorm_le_continuousNorm (d := d) hs hs'
  refine ⟨A, C * B, hA, hAfin, ENNReal.mul_pos hC.ne' hB.ne',
    ENNReal.mul_lt_top hCfin hBfin, ?_, ?_⟩
  · intro F
    obtain ⟨hbesov, hdiff⟩ := hnorm (boundedContinuousToLp F)
    exact ⟨hbesov.trans (mul_le_mul_right (continuousNorm_le_holderNorm hs.le F) A),
      (hholder F).trans ((mul_le_mul_right hdiff C).trans_eq (mul_assoc C B _).symm)⟩
  · intro T
    change inhomogeneousBesovNorm r s ∞ ∞ T < ∞ ↔ _
    constructor
    · intro hT
      obtain ⟨B', _, hB'fin, hdiff⟩ :=
        @besov_to_higherDifferences d hd r ∞ ∞ ⟨le_top⟩ ⟨le_top⟩
          1 s Nat.one_pos hs (by simpa using hs')
      obtain ⟨f, g, hgae, hgs, hsum, hf, _, hbound⟩ := hdiff T hT
      obtain ⟨F, hF⟩ := boundedContinuous_reconstruction hgae hgs hsum
      have hreg : Tempered.regularLp (boundedContinuousToLp F) = T :=
        (congrArg Tempered.regularLp hF).trans hf
      have hdiffFin : continuousNorm 1 s ∞ (boundedContinuousToLp F) < ∞ := by
        rw [hF]
        exact hbound.trans_lt (ENNReal.mul_lt_top hB'fin hT)
      exact ⟨F, hreg, (hholder F).trans_lt (ENNReal.mul_lt_top hCfin hdiffFin),
        fun G hG => boundedContinuousDistribution_injective (hG.trans hreg.symm)⟩
    · rintro ⟨F, hF, hfin, _⟩
      rw [← hF]
      exact (hnorm (boundedContinuousToLp F)).1.trans_lt
        (ENNReal.mul_lt_top hAfin ((continuousNorm_le_holderNorm hs.le F).trans_lt hfin))

end

end FourierAN06.Scales
