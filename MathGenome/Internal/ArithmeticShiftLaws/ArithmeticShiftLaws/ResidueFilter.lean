import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueFilter
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FilterTails
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal BigOperators
open Classical

namespace ArithmeticShiftLaws

open ResidueFilterSpec ResidueSpecs
open ResidueLimits (uniformResidues translationInvariant residuePosition)
open EntropyRates (factorRateLe residueRateZero)
open Extract (finiteWindowTests windowBoundaryBound)
open ShiftLimits.ProcessSpec (empiricalLaw shiftedRow shift finiteProjection finiteMarginal)

noncomputable section

private theorem continuous_divisorTerm (H : ℕ → ℂ) (k : ℕ) :
    Continuous (divisorTerm H k) := by
  let : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
  let f (r : ZMod (k + 1)) := if r = 0 then H (k + 1) else 0
  have he : divisorTerm H k = f ∘ residueValue (k + 1) := by
    funext z
    by_cases hz : residueValue (k + 1) z = 0 <;>
      simp [divisorTerm, ResidueSpecs.dividesValue, f, hz]
  rw [he]
  exact continuous_of_discreteTopology.comp (OrdinaryV89.ProfiniteInt.continuous_residue _)

private theorem divisorTerm_eLpNorm (H : ℕ → ℂ) (k : ℕ) :
    eLpNorm (divisorTerm H k) 1 haarValue =
      ‖H (k + 1)‖ₑ * (↑(k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
  let s : Set profiniteIntValue := {z | residueValue (k + 1) z = 0}
  have hs : MeasurableSet s :=
    (OrdinaryV89.ProfiniteInt.continuous_residue (k + 1)).measurable (measurableSet_singleton _)
  have hm : haarValue s = (↑(k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    (uniformResidues.2.2 _).mp rfl (k + 1) 0
  rw [eLpNorm_one_eq_lintegral_enorm (continuous_divisorTerm H k).measurable.aestronglyMeasurable]
  change (∫⁻ z, ‖divisorTerm H k z‖ₑ ∂haarValue) = _
  have he : (fun z => ‖divisorTerm H k z‖ₑ) = s.indicator (fun _ => ‖H (k + 1)‖ₑ) := by
    funext z
    by_cases hz : z ∈ s <;> simp [divisorTerm, ResidueSpecs.dividesValue, s] at hz ⊢ <;> simp [hz]
  rw [he, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, hm]

theorem residueFilter_absoluteConvergence : absoluteConvergenceStatement := by
  intro H hH
  have hsum : Summable (fun k : ℕ => ‖H (k + 1)‖ / ((k + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).2 hH
  have hpositive : ∀ k : ℕ, 0 ≤ ‖H (k + 1)‖ / ((k + 1 : ℕ) : ℝ) := fun _ => by positivity
  have heq (k : ℕ) : eLpNorm (divisorTerm H k) 1 haarValue =
      ENNReal.ofReal (‖H (k + 1)‖ / ((k + 1 : ℕ) : ℝ)) := by
    rw [divisorTerm_eLpNorm, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ofReal_norm, div_eq_mul_inv]
  have hae : ∀ᵐ z ∂haarValue, Summable (fun k : ℕ => ‖divisorTerm H k z‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hpositive hsum]
    exact ENNReal.ofReal_ne_top
  rw [ae_all_iff]
  intro h
  exact (translationInvariant (diagonalValue h)).quasiMeasurePreserving.ae hae

private theorem measurable_divisorSum (H : ℕ → ℂ) :
    Measurable (fun z => ∑' k : ℕ, divisorTerm H k z) :=
  Measurable.tsum fun k => (continuous_divisorTerm H k).measurable

private theorem probability_map_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

theorem residueFilter_zeroEntropy : zeroEntropyStatement := by
  intro H _
  let f : Path profiniteIntValue → Path ℂ :=
    fun x h => ∑' k : ℕ, divisorTerm H k (x h)
  have hf : Measurable f :=
    Measurable.of_eval fun h => (measurable_divisorSum H).comp (measurable_pi_apply h)
  let r : profiniteIntValue → Path profiniteIntValue := fun z h => translateValue h z
  have hr : Measurable r :=
    Measurable.of_eval fun h => (continuous_id.add continuous_const).measurable
  have hz := residueRateZero
  change Stationary (haarProbability.map r) ∧
    ShiftLimits.EntropySpec.processEntropy (haarProbability.map r) = 0 at hz
  have hb := factorRateLe (haarProbability.map r) hz.1 f hf (ae_of_all _ fun _ => rfl)
  change ShiftLimits.EntropySpec.processEntropy ((haarProbability.map r).map f) ≤
    ShiftLimits.EntropySpec.processEntropy (haarProbability.map r) at hb
  rw [hz.2] at hb
  have heq : (haarProbability.map r).map f = residueFilterLaw H :=
    probability_map_comp _ hr hf
  refine ⟨?_, le_antisymm (heq ▸ hb) bot_le⟩
  have hs {E : Type} [MeasurableSpace E] : Measurable (shift (E := E)) :=
    Measurable.of_eval fun h => measurable_pi_apply (h + 1)
  rw [← heq]
  change ((haarProbability.map r).map f).map shift = (haarProbability.map r).map f
  calc
    _ = (haarProbability.map r).map (shift ∘ f) := probability_map_comp _ hf hs
    _ = (haarProbability.map r).map (f ∘ shift) := rfl
    _ = ((haarProbability.map r).map shift).map f :=
      (probability_map_comp (haarProbability.map r) (hs (E := profiniteIntValue)) hf).symm
    _ = _ := congrArg (fun μ => μ.map f) hz.1


private def residueTruncation (H : ℕ → ℂ) (D : ℕ) (z : profiniteIntValue) : Path ℂ :=
  fun h => ∑ k ∈ Finset.range D, divisorTerm H k (translateValue h z)

private theorem continuous_residueTruncation (H : ℕ → ℂ) (D : ℕ) :
    Continuous (residueTruncation H D) := by
  apply continuous_pi
  intro h
  exact continuous_finsetSum _ fun k _ =>
    (continuous_divisorTerm H k).comp (continuous_id.add continuous_const)

private theorem measurable_residueFilterPath (H : ℕ → ℂ) :
    Measurable (residueFilterPath H) :=
  Measurable.of_eval fun _ => (measurable_divisorSum H).comp
    (continuous_id.add continuous_const).measurable

private theorem residueTruncation_tendsto (H : ℕ → ℂ)
    (hH : Summable (fun d : ℕ => ‖H d‖ / (d : ℝ))) :
    Tendsto (fun D => haarProbability.map (residueTruncation H D)) atTop (𝓝 (residueFilterLaw H)) := by
  have h := residueFilter_absoluteConvergence H hH
  exact (tendstoInDistribution_of_ae_tendsto
    (fun D => (continuous_residueTruncation H D).measurable.aemeasurable)
    (measurable_residueFilterPath H).aemeasurable (by
      filter_upwards [h] with z hz
      exact tendsto_pi_nhds.mpr fun t => (hz t).of_norm.tendsto_sum_tsum_nat)).tendsto

private theorem residueCentre_tendsto (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (fun n : ℕ => (n : profiniteIntValue))) atTop (𝓝 haarProbability) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (residuePosition N hN) continuous_fst
  have hfst : residuePositionLawValue.map Prod.fst = haarProbability := by
    apply Subtype.ext
    change Measure.map Prod.fst (haarValue.prod positionMeasureValue) = haarValue
    let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
    simp
  rw [hfst] at h
  refine h.congr (fun j => ?_)
  exact probability_map_comp _ (measurable_of_countable _) measurable_fst

private def truncationRow (H : ℕ → ℂ) (D : ℕ) : Path ℂ :=
  fun z => ∑ k ∈ Finset.range D, divisorTerm H k (diagonalValue z)

private theorem truncationRow_positive (H : ℕ → ℂ) (D : ℕ) (z : ℤ) (hz : 0 < z) :
    truncationRow H D z = TailCriteriaSpec.truncatedConvolution H CoreSpec.constantOne D z.toNat := by
  rw [truncationAsLifts H CoreSpec.constantOne D z.toNat (by omega)]
  apply Finset.sum_congr rfl
  intro k _
  let : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
  have hr : residueValue (k + 1) (diagonalValue z) = (z : ZMod (k + 1)) :=
    map_intCast (residueValue (k + 1)) _
  unfold divisorTerm ResidueSpecs.dividesValue
  have hdvd : (z : ZMod (k + 1)) = 0 ↔ k + 1 ∣ z.toNat := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.toNat_of_nonneg hz.le] using
      (Int.natCast_dvd_natCast (m := k + 1) (n := z.toNat))
  rw [hr, hdvd]
  by_cases hd : k + 1 ∣ z.toNat <;>
    simp only [ShiftLawSpec.divisibilityLift, CoreSpec.constantOne, PNat.mk_coe, hd, ite_true, ite_false,
      mul_one, mul_zero]

private theorem periodicTruncation_tendsto (H : ℕ → ℂ) (D : ℕ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => empiricalLaw (truncationRow H D) (N j)) atTop
      (𝓝 (haarProbability.map (residueTruncation H D))) := by
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (residueCentre_tendsto N hN) (continuous_residueTruncation H D)).congr (fun j => ?_)
  unfold empiricalLaw
  rw [probability_map_comp _ (measurable_of_countable _)
    (continuous_residueTruncation H D).measurable]
  congr 1
  funext n h
  simp [shiftedRow, residueTruncation, truncationRow, translateValue, diagonalValue]

private theorem signedTruncation_tendsto (H : ℕ → ℂ) (D : ℕ) (default : ℂ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    IsOrdinaryShiftLimitAlong default (fun _ =>
      TailCriteriaSpec.truncatedConvolution H CoreSpec.constantOne D) N
      (haarProbability.map (residueTruncation H D)) := by
  apply (finiteWindowTests _ _ _ _).mpr
  refine ⟨hN, fun W g => ?_⟩
  let a := truncationRow H D
  let b := CoreSpec.signedExtension default (TailCriteriaSpec.truncatedConvolution H CoreSpec.constantOne D)
  let A (j : ℕ) := ∫ x, g x ∂(finiteMarginal W (empiricalLaw a (N j)) : Measure _)
  let B (j : ℕ) := ∫ x, g x ∂(finiteMarginal W (empiricalLaw b (N j)) : Measure _)
  have hproj : Continuous (finiteProjection W (E := ℂ)) :=
    continuous_pi fun h => continuous_apply h.val
  have hA := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (periodicTruncation_tendsto H D N hN) hproj) g
  have hbound (j : ℕ) : ‖B j - A j‖ ≤
      2 * ‖g‖ * ((2 * (∑ h ∈ W, h.natAbs) : ℕ) : ℝ) / (N j : ℕ) :=
    windowBoundaryBound a b (N j) W g fun z hz => by
      have hpos : 0 < z := lt_of_lt_of_le Int.zero_lt_one (mem_Icc.mp hz).1
      simpa [a, b, CoreSpec.signedExtension, hpos] using truncationRow_positive H D z hpos
  have hbound_zero : Tendsto (fun j => 2 * ‖g‖ *
      ((2 * (∑ h ∈ W, h.natAbs) : ℕ) : ℝ) / (N j : ℕ)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hN)).const_mul
        (2 * ‖g‖ * ((2 * (∑ h ∈ W, h.natAbs) : ℕ) : ℝ))
  have hd : Tendsto (fun j => B j - A j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hbound hbound_zero)
  change Tendsto A atTop _ at hA
  change Tendsto B atTop _
  simpa only [zero_add, sub_add_cancel, finiteMarginal] using hd.add hA

private theorem constantOne_meanBound :
    FilterTailsSpec.AbsolutePrefixMeanBound (CoreSpec.constantOne : ℕ → ℂ) 1 := by
  intro N hN
  simp [CoreSpec.prefixAverage, CoreSpec.constantOne, Nat.ne_of_gt hN]

private theorem shiftTail_average (H : ℕ → ℂ)
    (hH : Summable (fun d : ℕ => ‖H d‖ / (d : ℝ))) (D : ℕ) (default : ℂ)
    (N : ℕ+) (h : ℤ) :
    CoreSpec.prefixAverage N (fun n =>
      ‖shiftedRow (CoreSpec.signedExtension default
          (CoreSpec.dirichletConvolution H CoreSpec.constantOne)) n h -
        shiftedRow (CoreSpec.signedExtension default
          (TailCriteriaSpec.truncatedConvolution H CoreSpec.constantOne D)) n h‖) ≤
    (1 + (h.natAbs : ℝ)) * reciprocalKernelTail H D := by
  let ab : ShiftLawSpec.AffineForm := ⟨1, ⟨0, Nat.one_pos⟩⟩
  have hlift (f : ℕ → ℂ) : ShiftLawSpec.divisibilityLift 1 f = f := by
    funext n
    change (if 1 ∣ n then f (n / 1) else 0) = _
    simp
  simpa [ab, ShiftLawSpec.affineReading, ShiftLawSpec.affineArgument, hlift, shiftedRow] using
    affineFilterTailBound H CoreSpec.constantOne 1 constantOne_meanBound hH ab 1 h default D N N.pos

private theorem finiteWindow_tail_test_bound (H : ℕ → ℂ)
    (hH : Summable (fun d : ℕ => ‖H d‖ / (d : ℝ))) (D : ℕ) (default : ℂ)
    (N : ℕ+) (W : Finset ℤ) {g : (W → ℂ) → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    ‖(∫ x, g x ∂(finiteMarginal W (ordinaryEmpiricalLaw default
        (CoreSpec.dirichletConvolution H CoreSpec.constantOne) N) : Measure (W → ℂ))) -
      (∫ x, g x ∂(finiteMarginal W (ordinaryEmpiricalLaw default
        (TailCriteriaSpec.truncatedConvolution H CoreSpec.constantOne D) N) : Measure (W → ℂ)))‖ ≤
    (L : ℝ) * (∑ h : W, (1 + (h.val.natAbs : ℝ))) * reciprocalKernelTail H D := by
  let a := shiftedRow (CoreSpec.signedExtension default
    (CoreSpec.dirichletConvolution H CoreSpec.constantOne))
  let b := shiftedRow (CoreSpec.signedExtension default
    (TailCriteriaSpec.truncatedConvolution H CoreSpec.constantOne D))
  let P := finiteProjection W (E := ℂ)
  have hp : Measurable P := Measurable.of_eval fun h => measurable_pi_apply h.val
  have hread (v : ℕ → Path ℂ) :
      (∫ x, g x ∂(finiteMarginal W ((ShiftLimits.ProcessSpec.uniformPrefix N).map v) : Measure _)) =
      CoreSpec.prefixAverage N (fun n => g (P (v n))) := by
    unfold finiteMarginal
    rw [probability_map_comp _ (measurable_of_countable v) hp,
      ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_of_countable _).aemeasurable hg.continuous.measurable.aestronglyMeasurable]
    exact (prefixAverage_eq_integral N N.pos _).symm
  change ‖(∫ x, g x ∂(finiteMarginal W ((ShiftLimits.ProcessSpec.uniformPrefix N).map a) : Measure _)) -
    (∫ x, g x ∂(finiteMarginal W ((ShiftLimits.ProcessSpec.uniformPrefix N).map b) : Measure _))‖ ≤ _
  rw [hread, hread]
  have hpoint (n : ℕ) : ‖g (P (a n)) - g (P (b n))‖ ≤
      (L : ℝ) * ∑ h : W, ‖a n h.val - b n h.val‖ := by
    apply hg.norm_sub_le_of_le
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
    intro h
    exact Finset.single_le_sum (f := fun h : W => ‖a n h.val - b n h.val‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ h)
  simp only [CoreSpec.prefixAverage]
  have hN : (0 : ℝ) ≤ ((N : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Real.norm_of_nonneg hN]
  calc
    _ ≤ (∑ n ∈ Finset.Icc 1 (N : ℕ), ‖g (P (a n)) - g (P (b n))‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ (∑ n ∈ Finset.Icc 1 (N : ℕ), (L : ℝ) * ∑ h : W, ‖a n h.val - b n h.val‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hpoint n) (by positivity)
    _ = (L : ℝ) * ∑ h : W, CoreSpec.prefixAverage N (fun n => ‖a n h.val - b n h.val‖) := by
      rw [← Finset.mul_sum, mul_div_assoc]
      congr 1
      simp only [CoreSpec.prefixAverage, Finset.sum_div]
      exact Finset.sum_comm
    _ ≤ (L : ℝ) * ∑ h : W, (1 + (h.val.natAbs : ℝ)) * reciprocalKernelTail H D :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun h _ => shiftTail_average H hH D default N h.val) L.coe_nonneg
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

private theorem tendsto_of_uniform_test_approximation
    {A : ℕ → ℝ} {B : ℕ → ℕ → ℝ} {c e : ℕ → ℝ} {a : ℝ}
    (hB : ∀ D, Tendsto (B D) atTop (𝓝 (c D))) (hc : Tendsto c atTop (𝓝 a))
    (he : Tendsto e atTop (𝓝 0)) (hAB : ∀ D n, dist (A n) (B D n) ≤ e D) :
    Tendsto A atTop (𝓝 a) := by
  simp_rw [Metric.tendsto_nhds] at hB hc ⊢
  intro ε hε
  have hsmall : 0 < ε / 3 := by positivity
  obtain ⟨D, hD, heD⟩ := ((hc (ε / 3) hsmall).and (he.eventually_lt_const hsmall)).exists
  filter_upwards [hB D (ε / 3) hsmall] with n hn
  have ht := (dist_triangle (A n) (B D n) a).trans
    (add_le_add le_rfl (dist_triangle (B D n) (c D) a))
  linarith [hAB D n]

theorem residueFilter_shiftConvergence : shiftConvergenceStatement := by
  intro H hH default N hN
  apply (finiteWindowTests _ _ _ _).mpr
  refine ⟨hN, fun W g => ?_⟩
  let μ (j : ℕ) := finiteMarginal W (ordinaryEmpiricalLaw default
    (CoreSpec.dirichletConvolution H CoreSpec.constantOne) (N j))
  let ν := finiteMarginal W (residueFilterLaw H)
  have hproj : Continuous (finiteProjection W (E := ℂ)) :=
    continuous_pi fun h => continuous_apply h.val
  suffices Tendsto μ atTop (𝓝 ν) from
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp this g
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f hf ⟨L, hfL⟩
  apply tendsto_of_uniform_test_approximation
    (B := fun D j => ∫ x, f x ∂(finiteMarginal W (ordinaryEmpiricalLaw default
      (TailCriteriaSpec.truncatedConvolution H CoreSpec.constantOne D) (N j)) : Measure _))
    (c := fun D => ∫ x, f x ∂(finiteMarginal W
      (haarProbability.map (residueTruncation H D)) : Measure _))
    (e := fun D => (L : ℝ) * (∑ h : W, (1 + (h.val.natAbs : ℝ))) * reciprocalKernelTail H D)
  · intro D
    exact (tendsto_iff_forall_lipschitz_integral_tendsto.mp
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
        (signedTruncation_tendsto H D default N hN).2 hproj)) f hf ⟨L, hfL⟩
  · exact (tendsto_iff_forall_lipschitz_integral_tendsto.mp
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
        (residueTruncation_tendsto H hH) hproj)) f hf ⟨L, hfL⟩
  · simpa only [mul_zero] using (reciprocalKernelTail_tendsto_zero H hH).const_mul
      ((L : ℝ) * ∑ h : W, (1 + (h.val.natAbs : ℝ)))
  · intro D j
    rw [dist_eq_norm]
    exact finiteWindow_tail_test_bound H hH D default (N j) W hfL

/-- The path obtained by evaluating the reciprocal-summable divisor filter on a residue orbit. -/
abbrev residueFilterPath := ResidueFilterSpec.residueFilterPath

/-- The pushforward of profinite Haar probability under the divisor-filter path. -/
abbrev residueFilterLaw := ResidueFilterSpec.residueFilterLaw

end
end ArithmeticShiftLaws
