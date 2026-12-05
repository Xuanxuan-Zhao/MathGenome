import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.BonyResonance
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.HomogeneousProjections
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The `L^r` convergence of the neighboring-scale part of the Bony decomposition. -/

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology

namespace AN06.Paraproducts

open AN06.Fourier AN06.FunctionSpaces
open P102.U2.CZLpData (Exponent StrongOperator)
open P102.U3.Mihlin (annulus scale scale_neg block)
open P102.U3.LittlewoodPaley
open Specs.AN06.Paraproducts (ResonantPair resonantTerm)

noncomputable section

variable {d : ℕ}

private theorem annulus_cutoff (χ : DyadicCutoff d) : Annular (annulus χ) := by
  refine ⟨χ.smooth.sub (χ.smooth.comp (contDiff_id.const_smul 2)), ?_, ?_⟩
  · intro ξ hξ
    have hsmall : ‖(2 : ℝ) • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith
    exact sub_eq_zero.mpr ((χ.eq_one ξ (by linarith)).trans (χ.eq_one _ hsmall).symm)
  · intro ξ hξ
    have hlarge : 2 ≤ ‖(2 : ℝ) • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith
    exact sub_eq_zero.mpr ((χ.eq_zero ξ (by linarith)).trans (χ.eq_zero _ hlarge).symm)

private theorem dyadicSymbol_eq_block (χ : DyadicCutoff d) (k : ℕ) (ξ : Euclidean d) :
    dyadicSymbol χ (k + 1) ξ = block χ ((k + 1 : ℕ) : ℤ) ξ := by
  rw [dyadicSymbol_succ, block, annulus, scale_neg, scale, zpow_natCast, smul_smul]
  have hpow : (2 : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ k)⁻¹ := by
    rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [hpow]

open private convolution_memLp convolutionLp convolutionLp_ae projection_schwartz
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.HomogeneousProjections

open private dyadicKernel_fourier
  from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces

private theorem projection_ae_dyadicPiece (hd : 1 ≤ d) (χ : DyadicCutoff d)
    (p : Exponent) (k : ℕ) (f : Lp ℂ p.val (volume : Measure (Euclidean d))) :
    (projection p (annulus χ) ((k + 1 : ℕ) : ℤ) f : Euclidean d → ℂ) =ᵐ[volume]
      dyadicPieceFun χ (k + 1) (Tempered.regularLp f) := by
  let j : ℤ := (k + 1 : ℕ)
  let K := dyadicKernel χ (k + 1)
  let C : StrongOperator d p := convolutionLp hd K.integrable
  have hproj := projections d hd (annulus χ) (annulus_cutoff χ) p j
  have hFourier (ξ : Euclidean d) : schwartzFourier d K ξ = (block χ j ξ : ℂ) := by
    rw [show K = dyadicKernel χ (k + 1) by rfl, dyadicKernel_fourier,
      dyadicSymbolSchwartz_apply, dyadicSymbol_eq_block]
  have hDense : DenseRange (fun g : Schwartz d => g.toLp p.val volume) :=
    SchwartzMap.denseRange_toLpCLM p.lt_top.ne
  have hEq : (projection p (annulus χ) j : StrongOperator d p) = C := by
    apply ContinuousLinearMap.ext
    have hm := hDense.equalizer (projection p (annulus χ) j).continuous C.continuous
      (show (fun g : Schwartz d => projection p (annulus χ) j (g.toLp p.val volume)) =
          (fun g : Schwartz d => C (g.toLp p.val volume)) by
        funext g
        apply Lp.ext
        exact (projection_schwartz p j hproj K g hFourier).trans
          (convolutionLp_ae hd K.integrable (g.memLp p.val volume)).symm)
    exact congrFun hm
  change (projection p (annulus χ) j f : Euclidean d → ℂ) =ᵐ[volume] _
  rw [hEq]
  have hC : (C f : Euclidean d → ℂ) =ᵐ[volume]
      AN06.Convolution.convolution (⇑K) (⇑f) := by
    simpa only [Lp.toLp_coeFn] using convolutionLp_ae hd K.integrable (Lp.memLp f)
  exact hC.trans (Eventually.of_forall fun x =>
    (dyadicPieceFun_regularLp_convolution χ (k + 1) f x).2.symm)

private theorem dyadicPiece_zero_bound (hd : 1 ≤ d) (χ : DyadicCutoff d)
    (p : Exponent) (f : Lp ℂ p.val (volume : Measure (Euclidean d))) :
    eLpNorm (dyadicPieceFun χ 0 (Tempered.regularLp f)) p.val volume ≤
      eLpNorm (⇑(dyadicKernel χ 0)) 1 volume * ‖f‖ₑ := by
  rw [show dyadicPieceFun χ 0 (Tempered.regularLp f) =
    AN06.Convolution.convolution (⇑(dyadicKernel χ 0)) (⇑f) from
      funext fun x => (dyadicPieceFun_regularLp_convolution χ 0 f x).2,
    Lp.enorm_def]
  exact (convolution_memLp hd p.one_lt.le (dyadicKernel χ 0).integrable (Lp.memLp f)).2.2

private theorem half_rpow_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem half_rpow_add_sq_le (a b : ℝ≥0∞) :
    (a ^ (2 : ℕ) + b) ^ (1 / 2 : ℝ) ≤ a + b ^ (1 / 2 : ℝ) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < (2 : ℕ))).mp
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, half_rpow_sq, add_sq, half_rpow_sq]
  exact add_le_add_left (le_self_add : a ^ 2 ≤ a ^ 2 + 2 * a * b ^ (1 / 2 : ℝ)) b

private theorem dyadicSquare_apply (χ : DyadicCutoff d) (u : Tempered.Distribution d)
    (x : Euclidean d) :
    triebelLizorkinSquare χ 0 u x =
      (∑' j : ℕ, ‖dyadicPieceFun χ j u x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  simp [triebelLizorkinSquare, Specs.AN06.FunctionSpaces.triebelLizorkinSquare]

private theorem dyadicSquare_bound (hd : 1 ≤ d) (χ : DyadicCutoff d) (p : Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ f : Lp ℂ p.val (volume : Measure (Euclidean d)),
        let S := triebelLizorkinSquare χ 0 (Tempered.regularLp f)
        (∀ᵐ x ∂volume, S x < (⊤ : ℝ≥0∞)) ∧ MemLp S p.val volume ∧
          eLpNorm S p.val volume ≤ (C : ℝ≥0∞) * ‖f‖ₑ := by
  obtain ⟨B, hB, hUpper⟩ := upper_bound d hd (annulus χ) (annulus_cutoff χ) p
  let A := (eLpNorm (⇑(dyadicKernel χ 0)) 1 volume).toNNReal
  have hA : (A : ℝ≥0∞) = eLpNorm (⇑(dyadicKernel χ 0)) 1 volume :=
    ENNReal.coe_toNNReal (memLp_one_iff_integrable.mpr (dyadicKernel χ 0).integrable).eLpNorm_ne_top
  refine ⟨A + B, add_pos_of_nonneg_of_pos zero_le hB, ?_⟩
  intro f
  let S := triebelLizorkinSquare χ 0 (Tempered.regularLp f)
  let H := infiniteSquare p (annulus χ) f
  let L := fun x => ‖dyadicPieceFun χ 0 (Tempered.regularLp f) x‖ₑ
  have hAll : ∀ᵐ x ∂volume, ∀ k : ℕ,
      projection p (annulus χ) ((k + 1 : ℕ) : ℤ) f x =
        dyadicPieceFun χ (k + 1) (Tempered.regularLp f) x :=
    ae_all_iff.2 (fun k => projection_ae_dyadicPiece hd χ p k f)
  have htail : ∀ᵐ x ∂volume,
      (∑' k : ℕ, ‖dyadicPieceFun χ (k + 1) (Tempered.regularLp f) x‖ₑ ^ (2 : ℕ)) ^
        (1 / 2 : ℝ) ≤ H x := by
    filter_upwards [hAll] with x hx
    simp_rw [← hx]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun k : ℕ => ((k + 1 : ℕ) : ℤ)) (by
        intro k l hkl
        exact Nat.succ.inj (Int.ofNat_inj.mp hkl))
      (fun j => ‖projection p (annulus χ) j f x‖ₑ ^ (2 : ℕ))
  have hpoint : ∀ᵐ x ∂volume, S x ≤ (L + H) x := by
    filter_upwards [htail] with x hx
    simp only [S, dyadicSquare_apply]
    rw [tsum_eq_zero_add' ENNReal.summable]
    exact (half_rpow_add_sq_le _ _).trans (add_le_add_right hx _)
  have hS : AEStronglyMeasurable S volume :=
    (measurable_triebelLizorkinSquare χ 0 (Tempered.regularLp f)).aestronglyMeasurable
  have hLnorm : eLpNorm L p.val volume ≤ (A : ℝ≥0∞) * ‖f‖ₑ := by
    rw [hA, eLpNorm_enorm _ (continuous_dyadicPieceFun χ 0 (Tempered.regularLp f)).aestronglyMeasurable]
    exact dyadicPiece_zero_bound hd χ p f
  have hH := (hUpper f).2
  have hnorm : eLpNorm S p.val volume ≤ ((A + B : ℝ≥0) : ℝ≥0∞) * ‖f‖ₑ := by
    calc
      eLpNorm S p.val volume ≤ eLpNorm (L + H) p.val volume :=
        eLpNorm_mono_enorm_ae hS (by simpa only [enorm_eq_self] using hpoint)
      _ ≤ eLpNorm L p.val volume + eLpNorm H p.val volume := eLpNorm_add_le p.one_lt.le
      _ ≤ _ := by
        rw [ENNReal.coe_add, add_mul]
        exact add_le_add hLnorm hH.2.2.2
  refine ⟨?_, hnorm.trans_lt ?_, hnorm⟩
  · filter_upwards [hpoint, hH.2.1] with x hx hHx
    exact hx.trans_lt (ENNReal.add_lt_top.mpr ⟨enorm_lt_top, hHx⟩)
  · rw [Lp.enorm_def]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp f).eLpNorm_lt_top

/-- Record the first index and the difference shifted into the range from zero to six. -/
private def firstIndexEmbedding : ResonantPair ↪ ℕ × Fin 7 where
  toFun jk :=
    ⟨jk.1.1, ⟨jk.1.2 + 3 - jk.1.1, by have h := jk.2.2; omega⟩⟩
  inj' := by
    intro ⟨⟨j, k⟩, hjk⟩ ⟨⟨j', k'⟩, hjk'⟩ h
    have hj := congrArg Prod.fst h
    have hk := congrArg (fun x : ℕ × Fin 7 => x.2.val) h
    change j = j' at hj
    change k + 3 - j = k' + 3 - j' at hk
    apply Subtype.ext
    change j < k + 4 ∧ k < j + 4 at hjk
    change j' < k' + 4 ∧ k' < j' + 4 at hjk'
    have hk' : k = k' := by omega
    cases hj
    cases hk'
    rfl

private instance : Countable ResonantPair := firstIndexEmbedding.injective.countable

private def swapPair : ResonantPair ≃ ResonantPair where
  toFun jk := ⟨jk.1.swap, jk.2.2, jk.2.1⟩
  invFun jk := ⟨jk.1.swap, jk.2.2, jk.2.1⟩
  left_inv jk := Subtype.ext (Prod.swap_swap jk.1)
  right_inv jk := Subtype.ext (Prod.swap_swap jk.1)

private theorem tsum_firstIndex_le (a : ℕ → ℝ≥0∞) :
    (∑' jk : ResonantPair, a jk.1.1) ≤ 7 * ∑' j, a j := by
  calc
    (∑' jk : ResonantPair, a jk.1.1) ≤ ∑' b : ℕ × Fin 7, a b.1 :=
      ENNReal.tsum_comp_le_tsum_of_injective firstIndexEmbedding.injective (a ∘ Prod.fst)
    _ = _ := by
      rw [ENNReal.tsum_prod' (f := fun b : ℕ × Fin 7 => a b.1), ← ENNReal.tsum_mul_left]
      congr 1
      funext j
      simp [tsum_fintype, nsmul_eq_mul]

private theorem tsum_secondIndex_le (b : ℕ → ℝ≥0∞) :
    (∑' jk : ResonantPair, b jk.1.2) ≤ 7 * ∑' j, b j := by
  rw [← swapPair.tsum_eq (fun jk : ResonantPair => b jk.1.2)]
  exact tsum_firstIndex_le b

private theorem tsum_mul_le_square {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] (a b : ι → ℝ≥0∞) :
    (∑' i, a i * b i) ≤
      (∑' i, a i ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * (∑' i, b i ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  let : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [inv_one, ← two_mul]
    exact ENNReal.mul_inv_cancel two_ne_zero (by norm_num)⟩
  have hasm := (measurable_of_countable a).aestronglyMeasurable (μ := Measure.count)
  have hbsm := (measurable_of_countable b).aestronglyMeasurable (μ := Measure.count)
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := 2) (q := 2) (r := 1) hasm hbsm
  rw [eLpNorm_one_eq_lintegral_enorm ((hasm.aemeasurable.mul hbsm.aemeasurable).aestronglyMeasurable),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hasm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hbsm] at h
  simpa only [lintegral_count, Pi.mul_apply, enorm_eq_self, ENNReal.toReal_ofNat,
    ENNReal.rpow_two] using h

private theorem tsum_resonant_mul_le (a b : ℕ → ℝ≥0∞) :
    (∑' jk : ResonantPair, a jk.1.1 * b jk.1.2) ≤
      7 * (∑' j, a j ^ (2 : ℕ)) ^ (1 / 2 : ℝ) *
        (∑' k, b k ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  let : MeasurableSpace ResonantPair := ⊤
  have : MeasurableSingletonClass ResonantPair := ⟨fun _ => trivial⟩
  have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc
    _ ≤ (∑' jk : ResonantPair, a jk.1.1 ^ (2 : ℕ)) ^ (1 / 2 : ℝ) *
        (∑' jk : ResonantPair, b jk.1.2 ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
      tsum_mul_le_square (fun jk : ResonantPair => a jk.1.1) (fun jk => b jk.1.2)
    _ ≤ (7 * ∑' j, a j ^ (2 : ℕ)) ^ (1 / 2 : ℝ) *
        (7 * ∑' k, b k ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow (tsum_firstIndex_le (fun j => a j ^ (2 : ℕ))) hpos)
        (ENNReal.rpow_le_rpow (tsum_secondIndex_le (fun k => b k ^ (2 : ℕ))) hpos)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpos, ENNReal.mul_rpow_of_nonneg _ _ hpos]
      rw [mul_mul_mul_comm, ← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [mul_assoc]

/-- An integrable pointwise majorant of the absolute sum gives convergence over finite subsets. -/
private theorem hasSum_toLp_of_dominated {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (r : Exponent) (a : ι → X → ℂ) (B : X → ℝ≥0∞)
    (hB : MemLp B r.val μ) (hmeas : ∀ i, Measurable (a i))
    (hdom : ∀ᵐ x ∂μ, (∑' i, ‖a i x‖ₑ) ≤ B x)
    (habs : ∀ᵐ x ∂μ, Summable (fun i => ‖a i x‖)) :
    ∃ (terms : ι → Lp ℂ r.val μ) (limit : Lp ℂ r.val μ),
      (∀ i, (terms i : X → ℂ) =ᵐ[μ] a i) ∧
      HasSum terms limit ∧
      (limit : X → ℂ) =ᵐ[μ] (fun x => ∑' i, a i x) ∧
      ‖limit‖ₑ ≤ eLpNorm B r.val μ := by
  let u := fun x => ∑' i, a i x
  have hu : Measurable u := Measurable.tsum hmeas
  have hu_bound : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ B x :=
    hdom.mono fun x hx => enorm_tsum_le_tsum_enorm.trans hx
  have huLp : MemLp u r.val μ := hB.of_le_enorm hu.aestronglyMeasurable
    (by simpa only [enorm_eq_self] using hu_bound)
  have haLp (i : ι) : MemLp (a i) r.val μ := hB.of_le_enorm
    (hmeas i).aestronglyMeasurable (by
      simpa only [enorm_eq_self] using hdom.mono (fun x hx => (ENNReal.le_tsum i).trans hx))
  let terms := fun i => (haLp i).toLp (a i)
  let limit := huLp.toLp u
  have hterms (i : ι) : (terms i : X → ℂ) =ᵐ[μ] a i := (haLp i).coeFn_toLp
  have hlimit : (limit : X → ℂ) =ᵐ[μ] u := huLp.coeFn_toLp
  refine ⟨terms, limit, hterms, ?_, hlimit, ?_⟩
  · change Tendsto (fun s : Finset ι => ∑ i ∈ s, terms i) atTop (𝓝 limit)
    apply Lp.tendsto_Lp_of_tendsto_eLpNorm u huLp
    let diff := fun (s : Finset ι) x => (∑ i ∈ s, a i x) - u x
    have hdiff_meas (s : Finset ι) : Measurable (diff s) :=
      (Finset.measurable_sum s fun i _ => hmeas i).sub hu
    have hdiff_limit : ∀ᵐ x ∂μ, Tendsto (fun s : Finset ι => diff s x) atTop (𝓝 0) := by
      filter_upwards [habs] with x hx
      have hs : Tendsto (fun s : Finset ι => ∑ i ∈ s, a i x) atTop (𝓝 (u x)) :=
        hx.of_norm.hasSum
      simpa only [sub_self] using hs.sub_const (u x)
    have hdiff_bound (s : Finset ι) : ∀ᵐ x ∂μ, ‖diff s x‖ₑ ≤ (B + B) x := by
      filter_upwards [hdom, hu_bound] with x hx hux
      exact enorm_sub_le.trans (add_le_add
        ((enorm_sum_le s (fun i => a i x)).trans ((ENNReal.sum_le_tsum s).trans hx)) hux)
    have hr₀ : r.val ≠ 0 := (zero_lt_one.trans r.one_lt).ne'
    have hr_pos : 0 < r.val.toReal := ENNReal.toReal_pos hr₀ r.lt_top.ne
    have hInt : (∫⁻ x, ((B + B) x) ^ r.val.toReal ∂μ) ≠ (⊤ : ℝ≥0∞) := by
      simpa only [enorm_eq_self] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hr₀ r.lt_top.ne (hB.add hB)).ne
    have hInt_lim : Tendsto (fun s : Finset ι => ∫⁻ x, ‖diff s x‖ₑ ^ r.val.toReal ∂μ)
        atTop (𝓝 0) := by
      have hz : (∫⁻ _ : X, (0 : ℝ≥0∞) ∂μ) = 0 := lintegral_zero
      rw [← hz]
      refine tendsto_lintegral_filter_of_dominated_convergence
        (F := fun s x => ‖diff s x‖ₑ ^ r.val.toReal) (f := fun _ => 0)
        (fun x => ((B + B) x) ^ r.val.toReal) ?_ ?_ hInt ?_
      · exact Eventually.of_forall fun s => (hdiff_meas s).enorm.pow_const _
      · exact Eventually.of_forall fun s =>
          (hdiff_bound s).mono fun _ h => ENNReal.rpow_le_rpow h hr_pos.le
      · filter_upwards [hdiff_limit] with x hx
        simpa [ENNReal.zero_rpow_of_pos hr_pos] using
          ((continuous_enorm.tendsto (0 : ℂ)).comp hx).ennrpow_const r.val.toReal
    have hNorm_lim : Tendsto (fun s : Finset ι => eLpNorm (diff s) r.val μ) atTop (𝓝 0) := by
      simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr₀ r.lt_top.ne
        (hdiff_meas _).aestronglyMeasurable]
      simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr_pos)] using
        hInt_lim.ennrpow_const (1 / r.val.toReal)
    refine hNorm_lim.congr' (Eventually.of_forall fun s => eLpNorm_congr_ae ?_)
    have hall := ae_all_iff.2 hterms
    filter_upwards [hall, Lp.coeFn_fun_finsetSum s terms] with x hx hs
    change (∑ i ∈ s, a i x) - u x = (∑ i ∈ s, terms i : Lp ℂ r.val μ) x - u x
    rw [hs]
    simp only [hx]
  · rw [Lp.enorm_def, eLpNorm_congr_ae hlimit]
    exact eLpNorm_mono_enorm_ae hu.aestronglyMeasurable
      (by simpa only [enorm_eq_self] using hu_bound)

/-- The resonant part of the Bony decomposition converges unconditionally in
`L^r`, with its absolute sum dominated by the two inhomogeneous square functions. -/
theorem bonyResonance : Specs.AN06.Paraproducts.bonyResonanceType := by
  intro d hd χ p₁ p₂ r hr
  let : ENNReal.HolderTriple p₁.val p₂.val r.val := ⟨hr⟩
  have hrpos : (0 : ℝ≥0∞) < r.val := zero_lt_one.trans r.one_lt
  obtain ⟨C₁, hC₁, hsq₁⟩ := dyadicSquare_bound hd χ p₁
  obtain ⟨C₂, hC₂, hsq₂⟩ := dyadicSquare_bound hd χ p₂
  let C : ℝ≥0 := 7 * C₁ * C₂
  refine ⟨C, mul_pos (mul_pos (by norm_num) hC₁) hC₂, ?_⟩
  intro f g
  let u := Tempered.regularLp f
  let v := Tempered.regularLp g
  let a := resonantTerm χ u v
  let S₁ := triebelLizorkinSquare χ 0 u
  let S₂ := triebelLizorkinSquare χ 0 v
  let B : Euclidean d → ℝ≥0∞ := fun x => 7 * S₁ x * S₂ x
  obtain ⟨hf, _, hfnorm⟩ := hsq₁ f
  obtain ⟨hg, _, hgnorm⟩ := hsq₂ g
  have hBnorm : eLpNorm B r.val volume ≤ (C : ℝ≥0∞) * ‖f‖ₑ * ‖g‖ₑ := by
    rw [show B = (fun x => 7 * (S₁ * S₂) x) by
      funext x
      exact mul_assoc _ _ _, eLpNorm_const_mul_ennreal_of_pos hrpos]
    calc
      7 * eLpNorm (S₁ * S₂) r.val volume ≤
          7 * (eLpNorm S₁ p₁.val volume * eLpNorm S₂ p₂.val volume) :=
        mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos hrpos)
      _ ≤ 7 * (((C₁ : ℝ≥0∞) * ‖f‖ₑ) * ((C₂ : ℝ≥0∞) * ‖g‖ₑ)) :=
        mul_le_mul' le_rfl (mul_le_mul' hfnorm hgnorm)
      _ = _ := by
        simp only [C, ENNReal.coe_mul, ENNReal.coe_ofNat]
        ac_rfl
  have hB : MemLp B r.val volume := by
    apply hBnorm.trans_lt
    rw [Lp.enorm_def, Lp.enorm_def]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_ne_top f).lt_top)
      (Lp.eLpNorm_ne_top g).lt_top
  have hdom : ∀ᵐ x ∂volume, (∑' i, ‖a i x‖ₑ) ≤ B x := .of_forall fun x => by
    simpa only [a, resonantTerm, enorm_mul, B, S₁, S₂, dyadicSquare_apply] using
      tsum_resonant_mul_le (fun j => ‖dyadicPieceFun χ j u x‖ₑ)
        (fun k => ‖dyadicPieceFun χ k v x‖ₑ)
  have habs : ∀ᵐ x ∂volume, Summable (fun i => ‖a i x‖) := by
    filter_upwards [hdom, hf, hg] with x hx hx₁ hx₂
    exact tsum_enorm_ne_top_iff_summable_norm.mp
      (hx.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hx₁) hx₂)).ne
  refine ⟨?_, ?_⟩
  · filter_upwards [habs, hdom] with x hx hbound
    exact ⟨hx, hbound⟩
  · have hmeas (i : ResonantPair) : Measurable (a i) :=
      ((continuous_dyadicPieceFun χ i.1.1 u).mul
        (continuous_dyadicPieceFun χ i.1.2 v)).measurable
    obtain ⟨terms, limit, hterms, hsum, hlimit, hbound⟩ :=
      hasSum_toLp_of_dominated volume r a B hB hmeas hdom habs
    exact ⟨terms, limit, hterms, hsum, hlimit, hbound.trans hBnorm⟩

end

end AN06.Paraproducts
