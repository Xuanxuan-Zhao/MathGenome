import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.InfiniteBackground
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ResidueBackground
open Filter MeasureTheory Set
open scoped Topology ENNReal ShiftLimits.ResidueBackgroundSpec

namespace ShiftLimits.InfiniteBackground

open InfiniteBackgroundSpec ResidueBackgroundSpec RotationTailData ValuationCostSpec
noncomputable section
set_option synthInstance.maxSize 300

open private integral_uniformPrefix_eq_sum from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
open private translate measurePreserving_translate from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private abbrev Alphabet := (Circle × Circle) × Background

private theorem truncate_eq_truncated (w : Phase) (B n : ℕ) :
    truncate w B n = truncated w (B : ℤ) n := by
  classical
  change n.factorization.prod (fun p k => (if p ≤ B then w p else 1) ^ k) = _
  let s := n.factorization.support ∪ (Finset.range (B + 1)).filter Nat.Prime
  rw [Finsupp.prod_of_support_subset _ (s := s) Finset.subset_union_left _ (by simp)]
  unfold truncated
  simp only [Int.toNat_natCast]
  calc
    _ = ∏ p ∈ s.filter (fun p => p ≤ B), w p ^ n.factorization p := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      split_ifs <;> simp
    _ = _ := by
      symm
      apply Finset.prod_subset
      · intro p hp
        have hm := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hp, by
          have := Finset.mem_range.mp hm.1
          omega⟩
      · intro p hp hp'
        have hp0 : n.factorization p = 0 := by
          by_contra hne
          have hprime : p.Prime := (Nat.mem_primeFactors.mp
            (show p ∈ n.factorization.support from Finsupp.mem_support_iff.mpr hne)).1
          exact hp' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hp).2
            omega), hprime⟩)
        simp [hp0]

private theorem prefix_integral (N : ℕ+) (f : ℕ → ℝ) :
    (∫ n, f n ∂(uniformPrefix N : Measure ℕ)) = average (N : ℕ) f := by
  rw [integral_uniformPrefix_eq_sum, ValuationCostSpec.average]
  congr 1
  have h : Finset.Icc 1 (N : ℕ) = Finset.Ico 1 ((N : ℕ) + 1) := by ext n; simp
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm]

private theorem first_character_eq
    {χ : LocalUniformity.ModelCharacter} {w : Phase} {N : ℕ → ℕ+}
    {μ : ProcessLaw Alphabet}
    (hμ : IsShiftLimitAlong (fun _ => adjoinRow χ w (phasePairRow χ w)) N μ) :
    ∀ᵐ x ∂(μ : Measure (Path Alphabet)), (x 0).1.1 = (x 0).2.2.1 := by
  let F : BoundedContinuousFunction (Path Alphabet) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => dist (x 0).1.1 (x 0).2.2.1, by fun_prop⟩
  have ht := (weakConverges_iff _ _ _).mp hμ.2 F
  have hz (j : ℕ) : (∫ x, F x ∂(empiricalLaw
      (adjoinRow χ w (phasePairRow χ w)) (N j) : Measure (Path Alphabet))) = 0 := by
    change (∫ x, F x ∂Measure.map (shiftedRow (adjoinRow χ w (phasePairRow χ w)))
      (uniformPrefix (N j) : Measure ℕ)) = 0
    rw [integral_map
      (measurable_of_countable _).aemeasurable F.continuous.measurable.aestronglyMeasurable]
    have hzero (n : ℕ) : F (shiftedRow (adjoinRow χ w (phasePairRow χ w)) n) = 0 := by
      change dist ((Phase.characterStar χ).circleExtend ((n : ℤ) + 0))
        ((Phase.characterStar χ).circleExtend ((n : ℤ) + 0)) = 0
      exact dist_self _
    simp only [hzero, integral_zero]
  simp only [hz] at ht
  have hzero := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0 : ℝ)))
  have ha := (integral_eq_zero_iff_of_nonneg (f := (F : Path Alphabet → ℝ))
    (fun x => show 0 ≤ dist (x 0).1.1 (x 0).2.2.1 from dist_nonneg)
    (F.integrable (μ := (μ : Measure (Path Alphabet))))).mp hzero
  filter_upwards [ha] with x hx
  exact dist_eq_zero.mp hx

private theorem truncated_error_bound
    {χ : LocalUniformity.ModelCharacter} {w : Phase} {N : ℕ → ℕ+}
    {μ : ProcessLaw Alphabet}
    (hμ : IsShiftLimitAlong (fun _ => adjoinRow χ w (phasePairRow χ w)) N μ)
    (r : ℕ → Circle)
    (hr : ∀ B, Tendsto (fun j => rotation w B (N j : ℕ)) atTop (𝓝 (r B)))
    {ε : ℝ} (hε : 0 < ε) (hw : Summable (chordWeight w)) :
    ∀ᶠ B : ℕ in atTop,
      (∫ x : Path Alphabet, dist (x 0).1.2 (r B * (x 0).2.2.2 (B : ℤ)) ∂(μ : Measure _)) ≤ ε := by
  filter_upwards [RotationTail.approximation w hw 0 (ε / 2) (by positivity)] with B hB
  let F (z : Circle) : BoundedContinuousFunction (Path Alphabet) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => dist (x 0).1.2 (z * (x 0).2.2.2 (B : ℤ)), by fun_prop⟩
  have ht := (weakConverges_iff _ _ _).mp hμ.2 (F (r B))
  apply le_of_tendsto ht
  have he : ∀ᶠ j in atTop, dist (rotation w B (N j : ℕ)) (r B) < ε / 2 :=
    (Metric.tendsto_nhds.mp (hr B)) _ (by positivity)
  filter_upwards [hμ.1.eventually hB, he] with j hj hj'
  let ν := (empiricalLaw (adjoinRow χ w (phasePairRow χ w)) (N j) : Measure (Path Alphabet))
  let hν : IsProbabilityMeasure ν := inferInstance
  let z := rotation w B (N j : ℕ)
  have hinter : (∫ x, F z x ∂ν) = shiftedError w B (N j : ℕ) 0 := by
    change (∫ x, F z x ∂Measure.map (shiftedRow (adjoinRow χ w (phasePairRow χ w)))
      (uniformPrefix (N j) : Measure ℕ)) = _
    rw [integral_map
      (measurable_of_countable _).aemeasurable (F z).continuous.measurable.aestronglyMeasurable,
      prefix_integral, shiftedError]
    unfold ValuationCostSpec.average
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : (0 : ℤ) < (n : ℤ) := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    change dist (w.circleExtend ((n : ℤ) + 0))
        (z * truncated w (B : ℤ) ((n : ℤ) + 0).toNat) = error w B (N j : ℕ) ((n : ℤ) + 0)
    rw [add_zero, error, Phase.zeroExtend_of_pos _ hn', Phase.zeroExtend_of_pos _ hn',
      truncate_eq_truncated]
    change dist (w ((n : ℤ).toNat) : ℂ) _ = _
    rw [dist_eq_norm, Circle.coe_mul]
  have hle (x : Path Alphabet) : F (r B) x ≤ F z x + dist z (r B) := by
    let y := (x 0).2.2.2 (B : ℤ)
    change dist (x 0).1.2 (r B * y) ≤ dist (x 0).1.2 (z * y) + dist z (r B)
    have hdist : dist (z * y) (r B * y) = dist z (r B) := by
      change dist ((z * y : Circle) : ℂ) ((r B * y : Circle) : ℂ) =
        dist (z : ℂ) (r B : ℂ)
      simp only [dist_eq_norm, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
    rw [← hdist]
    exact dist_triangle _ _ _
  calc
    (∫ x, F (r B) x ∂ν) ≤ ∫ x, (F z x + dist z (r B)) ∂ν :=
      integral_mono ((F (r B)).integrable (μ := ν))
        (((F z).integrable (μ := ν)).add (integrable_const _)) hle
    _ = shiftedError w B (N j : ℕ) 0 + dist z (r B) := by
      rw [integral_add ((F z).integrable (μ := ν)) (integrable_const _), hinter]
      simp
    _ ≤ ε := by linarith

private theorem decoder_of_mean_approximation
    {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {res : Ω → R} (hres : Measurable res)
    {y : Ω → Circle} (hy : Measurable y) (u : ℕ → R → Circle)
    (hu : ∀ B, Measurable (u B))
    (hmean : ∀ ε > (0 : ℝ), ∀ᶠ B in atTop, (∫ x, dist (y x) (u B (res x)) ∂μ) ≤ ε) :
    ∃ d : R → Circle, Measurable d ∧ ∀ᵐ x ∂μ, y x = d (res x) := by
  let f (B : ℕ) (x : Ω) : ℂ := u B (res x)
  let g (x : Ω) : ℂ := y x
  have hc : Measurable (fun z : Circle => (z : ℂ)) :=
    (show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).measurable
  have hf (B : ℕ) : Measurable (f B) := hc.comp ((hu B).comp hres)
  have hg : Measurable g := hc.comp hy
  have ht : Tendsto (fun B => ∫ x, dist (y x) (u B (res x)) ∂μ) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Eventually.of_forall fun B => ha.trans_le (integral_nonneg fun _ => dist_nonneg)
    · intro a ha
      exact (hmean (a / 2) (by positivity)).mono fun _ h => h.trans_lt (by linarith)
  have hnorm (B : ℕ) :
      eLpNorm (f B - g) 1 μ = ENNReal.ofReal (∫ x, dist (y x) (u B (res x)) ∂μ) := by
    have hm : Measurable (f B - g) := (hf B).sub hg
    have hi : Integrable (fun x => ‖(f B - g) x‖) μ := by
      apply (integrable_const (2 : ℝ)).mono' hm.norm.aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        rw [Pi.sub_apply, Real.norm_of_nonneg (norm_nonneg _)]
        calc
          _ ≤ ‖f B x‖ + ‖g x‖ := norm_sub_le _ _
          _ = 2 := by simp [f, g]; norm_num
    have hdist (x : Ω) : dist (y x) (u B (res x)) = ‖(f B - g) x‖ := by
      rw [dist_comm]
      change dist (f B x) (g x) = _
      exact dist_eq_norm _ _
    simp_rw [hdist]
    rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have he : Tendsto (fun B => eLpNorm (f B - g) 1 μ) atTop (𝓝 0) := by
    simpa only [hnorm, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero he).exists_seq_tendsto_ae
  let d (a : R) := limUnder atTop (fun j => u (k j) a)
  have hd : Measurable d :=
    (StronglyMeasurable.limUnder fun j => (hu (k j)).stronglyMeasurable).measurable
  refine ⟨d, hd, ?_⟩
  filter_upwards [hk] with x hx
  have hx' : Tendsto (fun j => u (k j) (res x)) atTop (𝓝 (y x)) :=
    tendsto_subtype_rng.mpr hx
  exact hx'.limUnder_eq.symm

/-- Decode both coordinates from the residues in a further joint limit. -/
theorem factor_conditional
    (adjoin : adjoinStatement.{0}) (projection : projectionStatement.{0})
    (decoding : decodingStatement) : factorStatement := by
  intro χ w hw N ν hν
  obtain ⟨r, ψ, hψ, hr⟩ := SeqCompactSpace.tendsto_subseq
    (fun j B => rotation w B (N j : ℕ))
  obtain ⟨φ, μ, hφ, hμ, hstat, hfirst⟩ :=
    adjoin (fun _ : ℕ => phasePairRow χ w) (N ∘ ψ) χ w (hν.1.comp hψ.tendsto_atTop)
  have hlimν : IsShiftLimitAlong (fun _ => phasePairRow χ w) (N ∘ ψ) ν :=
    ⟨hν.1.comp hψ.tendsto_atTop, hν.2.comp hψ.tendsto_atTop⟩
  let M := (N ∘ ψ) ∘ φ
  have hbg := projection (fun _ : ℕ => phasePairRow χ w) M χ w μ hμ
  obtain ⟨c, t, hc, ht, habg⟩ := decoding χ w M (secondProcessMarginal μ) hbg
  let q (x : Path Alphabet) : Path Background := fun i => (x i).2
  have hq : Measurable q :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  have hdecode := ae_of_ae_map hq.aemeasurable habg
  have hr' (B : ℕ) : Tendsto (fun j => rotation w B (M j : ℕ)) atTop (𝓝 (r B)) :=
    ((tendsto_pi_nhds.mp hr) B).comp hφ.tendsto_atTop
  let res (x : Path Alphabet) : Residues := (x 0).2.1
  let y (x : Path Alphabet) : Circle := (x 0).1.2
  let u (B : ℕ) (a : Residues) : Circle := r B * t (B : ℤ) a
  obtain ⟨d, hd, hd0⟩ := decoder_of_mean_approximation (μ : Measure (Path Alphabet))
    (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply 0)) : Measurable res)
    (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply 0)) : Measurable y)
    u (fun B => measurable_const.mul (ht (B : ℤ))) (by
      intro ε hε
      filter_upwards [truncated_error_bound hμ r hr' hε hw] with B hB
      apply le_trans (le_of_eq (integral_congr_ae ?_)) hB
      filter_upwards [hdecode] with x hx
      have hh := (hx 0).2 (B : ℤ)
      change (x 0).2.2.2 (B : ℤ) = t (B : ℤ) (res x) at hh
      change dist (y x) (u B (res x)) =
        dist (y x) (r B * (x 0).2.2.2 (B : ℤ))
      rw [hh])
  have h0 : ∀ᵐ x ∂(μ : Measure (Path Alphabet)),
      (x 0).1 = (c ((x 0).2.1), d ((x 0).2.1)) := by
    filter_upwards [first_character_eq hμ, hdecode, hd0] with x hχ hx hw'
    exact Prod.ext (hχ.trans (hx 0).1) hw'
  refine ⟨ψ ∘ φ, μ, c, d, hψ.comp hφ, hμ, hstat, hfirst ν hlimν, hc, hd, ?_⟩
  apply ae_all_iff.mpr
  intro i
  have hi := (measurePreserving_translate μ hstat i).quasiMeasurePreserving.tendsto_ae.eventually h0
  simpa only [translate, zero_add] using hi

/-- A one-site measurable observation cannot increase process entropy. -/
private theorem symbol_entropy_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw E) {f : E → F} (hf : Measurable f) :
    processEntropy (μ.map (symbolCoding f)) ≤ processEntropy μ := by
  unfold processEntropy EntropySpec.processEntropy
  refine iSup_le fun b => iSup_le fun Q => ?_
  let Q' : {g : E → Fin (b : ℕ) // Measurable g} := ⟨Q.val ∘ f, Q.property.comp hf⟩
  have hm : (μ.map (symbolCoding f)).map (symbolCoding Q.val) = μ.map (symbolCoding Q'.val) :=
    Subtype.ext (Measure.map_map (measurable_symbolCoding Q.property) (measurable_symbolCoding hf))
  rw [hm]
  exact le_trans (le_iSup (fun q : {g : E → Fin (b : ℕ) // Measurable g} =>
    ENNReal.ofReal (entropyRate (μ.map (symbolCoding q.val)))) Q') (le_iSup (fun b : ℕ+ =>
      ⨆ q : {g : E → Fin (b : ℕ) // Measurable g},
        ENNReal.ofReal (entropyRate (μ.map (symbolCoding q.val)))) b)

/-- Every prescribed joint limit has zero entropy. -/
theorem entropy_conditional
    (adjoin : adjoinStatement.{0}) (projection : projectionStatement.{0})
    (decoding : decodingStatement) (residueEntropy : ResidueBackgroundSpec.entropyStatement) :
    InfiniteBackgroundSpec.entropyStatement := by
  intro χ w hw N ν hν
  obtain ⟨φ, μ, c, d, _, hμ, _, hfirst, hc, hd, hdecode⟩ :=
    factor_conditional adjoin projection decoding χ w hw N ν hν
  let q (x : Path Alphabet) : Path Background := fun i => (x i).2
  have hq : Measurable q :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  have hr : Measurable residuePath :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  let η := (secondProcessMarginal μ).map residuePath
  let f (a : Residues) := (c a, d a)
  have hf : Measurable f := hc.prodMk hd
  have hη : processEntropy η = 0 :=
    (residueEntropy χ w (N ∘ φ) (secondProcessMarginal μ)
      (projection (fun _ : ℕ => phasePairRow χ w) (N ∘ φ) χ w μ hμ)).1
  have hmap : η.map (symbolCoding f) = ν := by
    rw [← hfirst]
    apply Subtype.ext
    change Measure.map (symbolCoding f) (Measure.map residuePath (Measure.map q (μ : Measure _))) =
      Measure.map (fun (x : Path Alphabet) i => (x i).1) (μ : Measure _)
    rw [Measure.map_map hr hq, Measure.map_map (measurable_symbolCoding hf) (hr.comp hq)]
    apply Measure.map_congr
    filter_upwards [hdecode] with x hx
    funext i
    exact (hx i).symm
  apply le_antisymm _ (show 0 ≤ processEntropy ν from zero_le)
  simpa only [hmap, hη] using symbol_entropy_le η hf

end
end ShiftLimits.InfiniteBackground

theorem _root_.«ShiftLimits».«InfiniteBackground».«entropy» : _root_.«ShiftLimits».«InfiniteBackgroundSpec».«entropyStatement» :=
  @_root_.«ShiftLimits».«InfiniteBackground».«entropy_conditional» (@_root_.«ShiftLimits».«ResidueBackground».«adjoin».{0}) (@_root_.«ShiftLimits».«ResidueBackground».«projection».{0}) (@_root_.«ShiftLimits».«ResidueBackground».«decoding») (@_root_.«ShiftLimits».«ResidueBackground».«entropy»)
theorem _root_.«ShiftLimits».«InfiniteBackground».«factor» : _root_.«ShiftLimits».«InfiniteBackgroundSpec».«factorStatement» :=
  @_root_.«ShiftLimits».«InfiniteBackground».«factor_conditional» (@_root_.«ShiftLimits».«ResidueBackground».«adjoin».{0}) (@_root_.«ShiftLimits».«ResidueBackground».«projection».{0}) (@_root_.«ShiftLimits».«ResidueBackground».«decoding»)
