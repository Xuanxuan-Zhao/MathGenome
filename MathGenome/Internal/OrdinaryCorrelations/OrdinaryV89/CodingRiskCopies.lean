import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRiskCopies
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApKernels
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped ENNReal BigOperators ProbabilityTheory

namespace OrdinaryV89.CodingRiskCopies

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingDrawsSpec CodingRiskSpec
  CodingRecenterSpec CodingRiskCopiesSpec

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open private z_shift_nat shift_dilate fractMeasurePreserving from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
  {η : ℝ}

private theorem coeff_measurable (seed : WindowSeed O η) {Q : ProfiniteInt → ℝ}
    (hQ : Measurable Q) (i : ℕ) : Measurable (coefficient seed Q i) := by
  have hz : Measurable (fun x => P.z x + (i : ProfiniteInt)) :=
    P.measurable_z.add_const _
  exact ((CodingWeight.measurable_weight seed.π₀ seed.wIn).comp hz).mul
    ((hQ.comp hz).sub_const _)

private theorem coeff_bound (seed : WindowSeed O η) {Q : ProfiniteInt → ℝ}
    (hQ : ∀ z, Q z ∈ Icc (0 : ℝ) 1) (i : ℕ) (x : Ω) :
    |coefficient seed Q i x| ≤ seed.M₀ := by
  letI := ProfiniteInt.haar_probability
  have h₀ : 0 ≤ ∫ z, Q z ∂ProfiniteInt.haar := integral_nonneg fun z => (hQ z).1
  have h₁ : (∫ z, Q z ∂ProfiniteInt.haar) ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := ProfiniteInt.haar)
      (f := Q) (C := 1) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hQ z).1]
        exact (hQ z).2)
    rw [Real.norm_eq_abs, abs_of_nonneg h₀] at this
    simpa [Measure.real] using this
  let z := P.z x + (i : ProfiniteInt)
  change |seed.rho z * (Q z - _)| ≤ _
  rw [abs_mul, abs_of_nonneg (show 0 ≤ seed.rho z from (seed.weight_bounds z).1)]
  have hd : |Q z - ∫ z', Q z' ∂ProfiniteInt.haar| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hQ z).1], by linarith [(hQ z).2]⟩
  exact (mul_le_mul_of_nonneg_left hd (seed.weight_bounds z).1).trans
    (by simpa using (seed.weight_bounds z).2)

private theorem selected_aemeasurable (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C)
    (s : ℝ) (j : ℤ) (hpool : CodingVersionsSpec.PoolReadable H C) :
    AEMeasurable (fun x : Ω × ℝ => finiteRisk O H j
      (revealedIndices P H C w (P.D a x.1) x.2 s) (P.D a x.1))
      ((P.M unitCutoff).prod offsetLaw) := by
  let μ := P.M unitCutoff
  let L := P.toPrefixData.lowPrimeInformation (H : ℝ)
  letI : MeasurableSpace Ω := mΩ
  let β := Marks H C × ℝ × ℝ
  let mβ : MeasurableSpace β := inferInstance
  let μp := @Measure.prod Ω ℝ mΩ inferInstance μ offsetLaw
  let mc : MeasurableSpace (Ω × ℝ) := inferInstanceAs (MeasurableSpace
    (@NullMeasurableSpace (Ω × ℝ) (mΩ.prod inferInstance) μp))
  have hD : @NullMeasurable Ω Ω mΩ L (P.D a) μ := by
    intro E hE
    have hn : @NullMeasurableSet Ω mΩ E P.toPrefixData.reference :=
      CodingModel.information_le_completed P.toPrefixData H E hE
    have hd := @NullMeasurableSet.preimage Ω Ω mΩ mΩ μ P.toPrefixData.reference
      (P.D a) E hn ⟨P.measurable_D a, by
        exact ((CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).map
          (P.measurable_D a)).trans (CodingObservable.dilation_nonsingular P a).absolutelyContinuous⟩
    exact hd
  have h₁ : @Measurable _ _ mc L (fun x : Ω × ℝ => P.D a x.1) :=
    @NullMeasurable.comp_fst Ω ℝ Ω mΩ inferInstance L μ offsetLaw _ hD
  have h₂ : @Measurable _ β mc mβ (fun x : Ω × ℝ => (w, x.2, s)) :=
    (measurable_const.prodMk (measurable_snd.prodMk measurable_const)).mono
      le_eventuallyMeasurableSpace le_rfl
  have hh : @Measurable _ _ mc (L.prod mβ)
      (fun x : Ω × ℝ => (P.D a x.1, w, x.2, s)) := h₁.prodMk h₂
  let risk' : Ω × β → ℝ := fun y => finiteRisk O H j
    (revealedIndices P H C y.2.1 y.1 y.2.2.1 y.2.2.2) y.1
  have hr : @Measurable _ ℝ (L.prod mβ) _ risk' :=
    (CodingVersions.jointMeasurability O H C hpool).2.2.2.1 j
  have hfin : @NullMeasurable (Ω × ℝ) ℝ (mΩ.prod inferInstance) _ (risk' ∘
      (fun x : Ω × ℝ => (P.D a x.1, w, x.2, s))) μp :=
    @Measurable.comp _ _ _ mc (L.prod mβ) _ _ _ hr hh
  exact hfin.aemeasurable

private theorem integral_average_difference {n : ℕ} (hn : 0 < n)
    (c d : ℝ) (f : Fin n → ℝ) (hf : ∀ i, |c - f i| ≤ d) :
    |c - (∑ i : Fin n, f i) / (n : ℝ)| ≤ d := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : c = c * (n : ℝ) / (n : ℝ) := by rw [mul_div_cancel_right₀ _ hn'.ne']
  conv_lhs => rw [hc]
  rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn']
  have he : c * (n : ℝ) - ∑ i : Fin n, f i = ∑ i : Fin n, (c - f i) := by
    rw [Finset.sum_sub_distrib]
    simp [mul_comm]
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa [mul_comm] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hf i))

theorem recentering : RecenteringStatement := by
  intro Ω mΩ P O η seed H C a w s Q hH hpool hQ hQbounds
  let μ := (P.M unitCutoff).prod offsetLaw
  letI := P.probability unitCutoff
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  apply integral_average_difference seed.n_pos
  intro i
  let T : Ω × ℝ → Ω × ℝ := fun x =>
    (shift P (i.val : ℤ) x.1, Int.fract (x.2 + offsetIncrement P H i.val x.1))
  have hT : MeasurePreserving T μ μ :=
    ((CodingObservable.shift_preserves P (i.val : ℤ)).1 unitCutoff).skew_product
      (by
        exact (measurable_snd.add (measurable_const.div
          (measurable_const.mul (P.measurable_u.comp measurable_fst)))).fract)
      (Eventually.of_forall fun x =>
        (fractMeasurePreserving (offsetIncrement P H i.val x)).map_eq)
  let f : Ω × ℝ → ℝ := fun x => risk O H C w (P.D a x.1) x.2 s
  let g : Ω × ℝ → ℝ := fun x => finiteRisk O H ((i.val : ℤ) * (a.val : ℤ))
    (revealedIndices P H C w (P.D a x.1) x.2 s) (P.D a x.1)
  let c : Ω × ℝ → ℝ := coefficient seed Q i.val ∘ Prod.fst
  let U : Set (Ω × ℝ) := {x | wrap P H i.val x.1 x.2}
  have hU : MeasurableSet U :=
    measurableSet_le measurable_const
      (measurable_snd.add (measurable_const.div
        (measurable_const.mul (P.measurable_u.comp measurable_fst))))
  have hf : AEMeasurable f μ := selected_aemeasurable H C a w s 0 hpool
  have hg : AEMeasurable g μ := selected_aemeasurable H C a w s _ hpool
  have hcm : Measurable c := (coeff_measurable seed hQ _).comp measurable_fst
  have hcb (x : Ω × ℝ) : |c x| ≤ seed.M₀ := coeff_bound seed hQbounds _ _
  have hbRisk := (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).ae_le
    ((CodingObservable.dilation_nonsingular P a).ae (CodingVersions.riskComparisons O H))
  have hbf : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hbRisk).mono fun x hx => (hx 0).1 _
  have hbg : ∀ᵐ x ∂μ, g x ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hbRisk).mono fun x hx =>
      (hx ((i.val : ℤ) * (a.val : ℤ))).1 _
  have hfb := hT.quasiMeasurePreserving.ae hbf
  have hfg : ∀ᵐ x ∂μ, x ∉ U → f (T x) = g x := by
    filter_upwards [
      Measure.quasiMeasurePreserving_fst.ae (CodingRecenter.recenteredRisk O H a i.val hH),
      Measure.quasiMeasurePreserving_snd.ae CodingRisk.offsetLaw_ae_mem] with x hx hξ hn
    simpa only [f, g, T, ← shift_dilate P a i.val x.1] using
      (hx C w x.2 hξ hn s).1.symm
  have hi₁ : Integrable (fun x => c x * f (T x)) μ := by
    refine ⟨(hcm.aemeasurable.mul (hf.comp_quasiMeasurePreserving
      hT.quasiMeasurePreserving)).aestronglyMeasurable, .of_bounded (C := seed.M₀) ?_⟩
    filter_upwards [hfb] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)).trans (by simpa using hcb x)
  have hi₂ : Integrable (fun x => c x * g x) μ := by
    refine ⟨(hcm.aemeasurable.mul hg).aestronglyMeasurable, .of_bounded (C := seed.M₀) ?_⟩
    filter_upwards [hbg] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)).trans (by simpa using hcb x)
  have he : integralRisk seed H C a w s Q = ∫ x, c x * f (T x) ∂μ := by
    unfold integralRisk
    let k : Ω × ℝ → ℝ := fun x => coefficient seed Q 0 x.1 * f x
    have hk : AEMeasurable k μ := ((coeff_measurable seed hQ 0).comp
      measurable_fst).aemeasurable.mul hf
    change (∫ x, k x ∂μ) = _
    conv_lhs => rw [← hT.map_eq]
    rw [integral_map hT.measurable.aemeasurable (hT.map_eq.symm ▸ hk.aestronglyMeasurable)]
    congr with x
    simp [k, c, T, coefficient, z_shift_nat]
  change |integralRisk seed H C a w s Q - ∫ x, c x * g x ∂μ| ≤ _
  rw [he, ← integral_sub hi₁ hi₂]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ᵐ x ∂μ, |c x * f (T x) - c x * g x| ≤ U.indicator (fun _ => seed.M₀) x := by
    filter_upwards [hfb, hbg, hfg] with x h1 h2 heq
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, ← mul_sub, abs_mul]
      have hd : |f (T x) - g x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans (by simpa using hcb x)
    · rw [Set.indicator_of_notMem hx, heq hx, sub_self, abs_zero]
  calc
    _ ≤ ∫ x, U.indicator (fun _ => seed.M₀) x ∂μ :=
      integral_mono_ae (hi₁.sub hi₂).abs ((integrable_const _).indicator hU) hb
    _ = seed.M₀ * (μ U).toReal := by rw [integral_indicator hU, setIntegral_const]; simp [Measure.real, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans seed.M₀_ge_one)
      apply ENNReal.toReal_mono
      · exact ne_of_lt (calc
          wrapBound H seed.n ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
            lintegral_mono fun _ => by simpa using min_le_left (1 : ℝ) _
          _ < ⊤ := by simp [Real.volume_Ioc])
      · exact CodingRecenter.wrapProbability P H seed.n i.val hH i.isLt

/-- Enlarging only the base sigma-algebra in a kernel product leaves the
original kernel law on the smaller base. -/
private theorem map_compProd_base {X K : Type*} {mX F : MeasurableSpace X}
    [mK : MeasurableSpace K] (μ : @Measure X mX) [IsProbabilityMeasure μ]
    (hF : F ≤ mX) (κ : @Kernel X K F mK) [IsMarkovKernel κ] :
    let J : @Measurable X X mX F id := measurable_id'' hF
    @Measure.map (X × K) (X × K) (mX.prod mK) (F.prod mK) id
      (μ ⊗ₘ Kernel.comap κ id J) = ((@Measure.map X X mX F id μ) ⊗ₘ κ) := by
  intro J
  letI : MeasurableSpace X := F
  ext A hA
  have hId : @Measurable (X × K) (X × K) (mX.prod mK) (F.prod mK) id :=
    (J.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hId hA, Measure.compProd_apply hA,
    Measure.compProd_apply (hId hA)]
  rw [@lintegral_map X X mX F μ _ id (Kernel.measurable_kernel_prodMk_left hA) J]
  rfl

/-- Conditional resampling preserves joint laws with any readable data. -/
private theorem projection_laws {X K : Type*} {mX F : MeasurableSpace X}
    [mK : MeasurableSpace K] (μ : @Measure X mX) [IsProbabilityMeasure μ]
    (hF : F ≤ mX) (W : X → K) (hW : Measurable[mX] W)
    (κ : @Kernel X K F mK) [IsMarkovKernel κ]
    (hκ : @ApDisintegration.Specs.Disintegrates X X K mX F mK μ id W κ) :
    let m := mX.prod (mK.prod mK)
    let ν : @Measure (X × K × K) m :=
      μ ⊗ₘ Kernel.comap (κ ×ₖ κ) id (measurable_id'' hF)
    let μF := @Measure.map X X mX F id μ
    let b : X × K × K → X := Prod.fst
    let d₁ : X × K × K → K := fun p => p.2.1
    let d₂ : X × K × K → K := fun p => p.2.2
    @MeasurePreserving _ _ m mX b ν μ ∧
      @ApDisintegration.Specs.Disintegrates (X × K × K) X (K × K)
        m F (mK.prod mK) ν b Prod.snd (κ ×ₖ κ) ∧
      (∀ d ∈ ({d₁, d₂} : Set (X × K × K → K)),
        @Measure.map _ _ m (F.prod mK) (fun p => (b p, d p)) ν =
          @Measure.map _ _ mX (F.prod mK) (fun x => (x, W x)) μ) := by
  intro m ν μF b d₁ d₂
  have hb : @MeasurePreserving _ _ m mX b ν μ := by
    letI : MeasurableSpace X := mX
    exact ⟨measurable_fst, Measure.fst_compProd μ _⟩
  have hmap := map_compProd_base μ hF (κ ×ₖ κ)
  refine ⟨hb, ?_, ?_⟩
  · unfold ApDisintegration.Specs.Disintegrates
    have hbase : @Measure.map _ _ m F b ν = μF := by
      letI : MeasurableSpace X := mX
      have hm : @Measurable _ _ m mX b := hb.measurable
      have h := @Measure.map_map _ _ _ m mX F ν id b (measurable_id'' hF) hm
      change _ = @Measure.map _ _ m F b ν at h
      rw [hb.map_eq] at h
      exact h.symm
    rw [hbase]
    exact hmap.symm
  · intro d hd
    letI : MeasurableSpace X := F
    have hId : @Measurable _ _ m (F.prod (mK.prod mK)) id :=
      ((measurable_id'' hF).comp measurable_fst).prodMk measurable_snd
    have aux (e : K × K → K) (he : Measurable e)
        (hk : (κ ×ₖ κ).map e = κ) :
        @Measure.map _ _ m (F.prod mK) (Prod.map id e) ν =
          @Measure.map _ _ mX (F.prod mK) (fun x => (x, W x)) μ := by
      have hh := @Measure.map_map _ _ _ m (F.prod (mK.prod mK)) (F.prod mK)
        ν (Prod.map id e) id (measurable_id.prodMap he) hId
      change _ = @Measure.map _ _ m (F.prod mK) (Prod.map id e) ν at hh
      rw [← hh]
      have hl : @Measure.map _ _ m (F.prod (mK.prod mK)) id ν = μF ⊗ₘ (κ ×ₖ κ) := hmap
      rw [hl, ← Measure.compProd_map he, hk]
      exact hκ
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hd :
        d = d₁ ∨ d = d₂) with rfl | rfl
    · apply aux Prod.fst measurable_fst
      exact (Kernel.fst_eq (κ ×ₖ κ)).symm.trans (Kernel.fst_prod κ κ)
    · apply aux Prod.snd measurable_snd
      exact (Kernel.snd_eq (κ ×ₖ κ)).symm.trans (Kernel.snd_prod κ κ)

private theorem entropy_shared {X Y A : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : MeasurableSpace X} (hL : L ≤ mX) {x b : Y → X}
    (hx : @MeasurePreserving Y X mY mX x ν μ) (hb : @MeasurePreserving Y X mY mX b ν μ)
    (hshare : ∀ E, MeasurableSet[L] E → x ⁻¹' E =ᵐ[ν] b ⁻¹' E)
    {W : X → A} (hW : Measurable[mX] W) :
    @ApEntropyDefsSpec.conditionalEntropy A Y mY ν (L.comap b) (W ∘ x) =
      @ApEntropyDefsSpec.conditionalEntropy A X mX μ L W := by
  classical
  let G := L.comap b
  have hG : G ≤ mY :=
    (MeasurableSpace.comap_mono hL).trans
      (@Measurable.comap_le Y X mY mX b (@MeasurePreserving.measurable Y X mY mX _ _ _ hb))
  have hprob (a : A) :
      (@ApEntropyDefsSpec.conditionalLaw A X mX μ L W · a) ∘ b =ᵐ[ν]
        (@ApEntropyDefsSpec.conditionalLaw A Y mY ν G (W ∘ x) · a) := by
    let U := W ⁻¹' {a}
    have hU : MeasurableSet[mX] U := @hW {a} (measurableSet_singleton _)
    let u := U.indicator fun _ => (1 : ℝ≥0∞)
    have hu : Measurable[mX] u := measurable_const.indicator hU
    have he : (μ⁻[u | L]) ∘ b =ᵐ[ν] ν⁻[u ∘ x | G] := by
      refine ae_eq_condLExp hG ν _ ((measurable_condLExp L μ u).comp
        (@Measurable.of_comap_le Y X G L b le_rfl)) ?_
      rintro _ ⟨E, hE, rfl⟩
      calc
        ∫⁻ y in b ⁻¹' E, μ⁻[u | L] (b y) ∂ν =
            ∫⁻ y in E, μ⁻[u | L] y ∂μ :=
          @MeasurePreserving.setLIntegral_comp_preimage Y X mY mX ν μ b hb E
            (hL E hE) _ ((measurable_condLExp L μ u).mono hL le_rfl)
        _ = ∫⁻ y in E, u y ∂μ := setLIntegral_condLExp hL μ u hE
        _ = ∫⁻ y in x ⁻¹' E, u (x y) ∂ν :=
          (@MeasurePreserving.setLIntegral_comp_preimage Y X mY mX ν μ x hx E
            (hL E hE) _ hu).symm
        _ = ∫⁻ y in b ⁻¹' E, u (x y) ∂ν := by
          exact congrArg (fun r : @Measure Y mY => ∫⁻ y, u (x y) ∂r)
            (Measure.restrict_congr_set (hshare E hE))
    have hU' : (W ∘ x ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) = u ∘ x := by
      ext y
      rfl
    unfold ApEntropyDefsSpec.conditionalLaw
    rw [hU']
    exact he.fun_comp ENNReal.toReal
  have hh : (fun y => ApEntropyDefsSpec.entropy
      (@ApEntropyDefsSpec.conditionalLaw A X mX μ L W (b y))) =ᵐ[ν]
      (fun y => ApEntropyDefsSpec.entropy (@ApEntropyDefsSpec.conditionalLaw A Y mY ν G (W ∘ x) y)) :=
    (ae_all_iff.mpr hprob).mono fun y hy => congrArg ApEntropyDefsSpec.entropy (funext hy)
  unfold ApEntropyDefsSpec.conditionalEntropy
  rw [← @lintegral_congr_ae Y mY ν _ _ hh]
  have he : Measurable[L] (fun x =>
      ApEntropyDefsSpec.entropy (@ApEntropyDefsSpec.conditionalLaw A X mX μ L W x)) := by
    unfold ApEntropyDefsSpec.entropy
    letI : MeasurableSpace X := L
    exact Measurable.tsum fun a => ENNReal.measurable_ofReal.comp
      (Real.continuous_negMulLog.measurable.comp (@OrdinaryV89.conditionalLaw_measurable A X mX μ L W a))
  exact @MeasurePreserving.lintegral_comp Y X mY mX ν μ b hb _ (he.mono hL le_rfl)

/-- A real variable readable modulo null sets has a representative measurable
in the indicated information. -/
private theorem readable_real_version {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {G : MeasurableSpace Y} {f : Y → ℝ} (hf : EventuallyMeasurable G (ae ν) f) :
    ∃ g, Measurable[G] g ∧ f =ᵐ[ν] g := by
  classical
  let e := Measurable.measurableEmbedding (measurable_mapNatBool ℝ) (injective_mapNatBool ℝ)
  have hg (n : ℕ) : ∃ E, MeasurableSet[G] E ∧
      (f ⁻¹' natGeneratingSequence ℝ n) =ᵐ[ν] E := hf (measurableSet_natGeneratingSequence n)
  choose E hE he using hg
  let c : Y → ℕ → Bool := fun y n => decide (y ∈ E n)
  have hc : Measurable[G] c := measurable_pi_iff.mpr fun n => by
    apply measurable_to_bool
    simpa [c, Set.preimage] using hE n
  refine ⟨e.invFun ∘ c, e.measurable_invFun.comp hc, ?_⟩
  filter_upwards [ae_all_iff.mpr he] with y hy
  have hh : mapNatBool ℝ (f y) = c y := by
    funext n
    simp only [mapNatBool, c]
    exact congrArg (fun p => @decide p (Classical.propDecidable p)) (hy n)
  exact (e.leftInverse_invFun (f y)).symm.trans (congrArg e.invFun hh)

private theorem gap_lipschitz {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |gap a b - gap c d| ≤ 2 * (|a - c| + |b - d|) := by
  have hdiff : |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
    rw [show (a - b) - (c - d) = (a - c) - (b - d) by ring]
    exact abs_sub _ _
  have hsum : |(a - b) + (c - d)| ≤ 4 := by
    exact (abs_add_le _ _).trans (by
      linarith [abs_sub a b, abs_sub c d])
  rw [show gap a b - gap c d = ((a - b) - (c - d)) * ((a - b) + (c - d)) / 2 by
    unfold gap
    ring, abs_div, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith [mul_le_mul hdiff hsum (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))]

private theorem integrate_average_abs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (r e : Fin n → X → ℝ)
    (hr : ∀ i x, 0 ≤ r i x)
    (h0 : ∀ i, Integrable (r i) μ)
    (h1 : ∀ i, Integrable (fun x => r i x * |e i x|) μ)
    (h2 : ∀ i, Integrable (fun x => r i x * |e i x| ^ 2) μ)
    (hmass : ∀ i, ∫ x, r i x ∂μ ≤ 1)
    (herror : (∑ i : Fin n, ∫ x, r i x * |e i x| ^ 2 ∂μ) / (n : ℝ) ≤ η) :
    (∑ i : Fin n, ∫ x, r i x * |e i x| ∂μ) / (n : ℝ) ≤ Real.sqrt η := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs := Real.sqrt_pos.mpr hη
  have hsq := Real.sq_sqrt hη.le
  have hi (i : Fin n) : (2 * Real.sqrt η) * (∫ x, r i x * |e i x| ∂μ) ≤
      η + ∫ x, r i x * |e i x| ^ 2 ∂μ := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ x, η * r i x + r i x * |e i x| ^ 2 ∂μ := by
        refine integral_mono ((h1 i).const_mul _) (((h0 i).const_mul _).add (h2 i))
          (fun x => ?_)
        have he : (2 * Real.sqrt η) * |e i x| ≤ η + |e i x| ^ 2 := by
          nlinarith [sq_nonneg (|e i x| - Real.sqrt η)]
        nlinarith [mul_le_mul_of_nonneg_left he (hr i x)]
      _ ≤ _ := by
        rw [integral_add ((h0 i).const_mul _) (h2 i), integral_const_mul]
        exact add_le_add_left (by simpa using mul_le_mul_of_nonneg_left (hmass i) hη.le) _
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hh
  rw [div_le_iff₀ hn'] at herror
  rw [div_le_iff₀ hn']
  have hb : (2 * Real.sqrt η) * (∑ i : Fin n, ∫ x, r i x * |e i x| ∂μ) ≤
      (2 * Real.sqrt η) * (Real.sqrt η * n) := by nlinarith
  exact le_of_mul_le_mul_left hb (by positivity)

private theorem bounded_integrable {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} [IsFiniteMeasure ν] {f : Z → ℝ} (hf : AEMeasurable f ν)
    {C : ℝ} (hC : ∀ᵐ p ∂ν, |f p| ≤ C) : Integrable f ν :=
  ⟨hf.aestronglyMeasurable, .of_bounded (by simpa only [Real.norm_eq_abs] using hC)⟩

private theorem replacement_bound {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) {η M : ℝ} (hη : 0 < η)
    (r c v₁ v₂ y₁ y₂ : Fin n → Z → ℝ)
    (hr : ∀ i p, r i p ∈ Icc (0 : ℝ) M) (hc : ∀ i p, |c i p| ≤ r i p)
    (hmeas : ∀ i, AEMeasurable (r i) ν ∧ AEMeasurable (c i) ν ∧
      AEMeasurable (v₁ i) ν ∧ AEMeasurable (v₂ i) ν ∧ AEMeasurable (y₁ i) ν ∧
      AEMeasurable (y₂ i) ν)
    (hunit : ∀ i p, |v₁ i p| ≤ 1 ∧ |v₂ i p| ≤ 1 ∧ |y₁ i p| ≤ 1 ∧ |y₂ i p| ≤ 1)
    (hmass : ∀ i, ∫ p, r i p ∂ν ≤ 1)
    (herror₁ : (∑ i : Fin n, ∫ p, r i p * |v₁ i p - y₁ i p| ^ 2 ∂ν) / (n : ℝ) ≤ η)
    (herror₂ : (∑ i : Fin n, ∫ p, r i p * |v₂ i p - y₂ i p| ^ 2 ∂ν) / (n : ℝ) ≤ η) :
    |(∑ i : Fin n, ∫ p, c i p * gap (v₁ i p) (v₂ i p) ∂ν) / (n : ℝ) -
     (∑ i : Fin n, ∫ p, c i p * gap (y₁ i p) (y₂ i p) ∂ν) / (n : ℝ)| ≤
      4 * Real.sqrt η := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 (i : Fin n) : Integrable (r i) ν := bounded_integrable (hmeas i).1
    (Eventually.of_forall fun p => by simpa [abs_of_nonneg (hr i p).1] using (hr i p).2)
  have errbound {f g : Fin n → Z → ℝ} (hf : ∀ i p, |f i p| ≤ 1)
      (hg : ∀ i p, |g i p| ≤ 1) (hfm : ∀ i, AEMeasurable (f i) ν)
      (hgm : ∀ i, AEMeasurable (g i) ν) (k : ℕ) (i : Fin n) :
      Integrable (fun p => r i p * |f i p - g i p| ^ k) ν := by
    refine bounded_integrable ((hmeas i).1.mul ((continuous_abs.measurable.comp_aemeasurable ((hfm i).sub (hgm i))).pow_const k))
      (C := M * 2 ^ k) (Eventually.of_forall fun p => ?_)
    have he : |f i p - g i p| ≤ 2 := (abs_sub _ _).trans (by linarith [hf i p, hg i p])
    rw [abs_of_nonneg (mul_nonneg (hr i p).1 (pow_nonneg (abs_nonneg _) _))]
    exact mul_le_mul (hr i p).2 (pow_le_pow_left₀ (abs_nonneg _) he _)
      (pow_nonneg (abs_nonneg _) _) ((hr i p).1.trans (hr i p).2)
  have h₁ := errbound (fun i p => (hunit i p).1) (fun i p => (hunit i p).2.2.1)
    (fun i => (hmeas i).2.2.1) (fun i => (hmeas i).2.2.2.2.1)
  have h₂ := errbound (fun i p => (hunit i p).2.1) (fun i p => (hunit i p).2.2.2)
    (fun i => (hmeas i).2.2.2.1) (fun i => (hmeas i).2.2.2.2.2)
  have hi₁ := integrate_average_abs hn hη r (fun i p => v₁ i p - y₁ i p)
    (fun i p => (hr i p).1) h0 (fun i => by simpa only [pow_one] using h₁ 1 i)
    (h₁ 2) hmass herror₁
  have hi₂ := integrate_average_abs hn hη r (fun i p => v₂ i p - y₂ i p)
    (fun i p => (hr i p).1) h0 (fun i => by simpa only [pow_one] using h₂ 1 i)
    (h₂ 2) hmass herror₂
  have hInt {f g : Fin n → Z → ℝ} (hf : ∀ i p, |f i p| ≤ 1)
      (hg : ∀ i p, |g i p| ≤ 1) (hfm : ∀ i, AEMeasurable (f i) ν)
      (hgm : ∀ i, AEMeasurable (g i) ν) (i : Fin n) :
      Integrable (fun p => c i p * gap (f i p) (g i p)) ν := by
    unfold gap
    refine bounded_integrable ((hmeas i).2.1.mul
      ((((hfm i).sub (hgm i)).pow_const 2).div_const 2)) (C := M * 2)
      (Eventually.of_forall fun p => ?_)
    have hd : |f i p - g i p| ≤ 2 := (abs_sub _ _).trans (by linarith [hf i p, hg i p])
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (f i p - g i p) ^ 2 / 2)]
    refine mul_le_mul ((hc i p).trans (hr i p).2) ?_ (by positivity)
      ((hr i p).1.trans (hr i p).2)
    nlinarith [sq_abs (f i p - g i p), abs_nonneg (f i p - g i p)]
  have hv := hInt (fun i p => (hunit i p).1) (fun i p => (hunit i p).2.1)
    (fun i => (hmeas i).2.2.1) (fun i => (hmeas i).2.2.2.1)
  have hy := hInt (fun i p => (hunit i p).2.2.1) (fun i p => (hunit i p).2.2.2)
    (fun i => (hmeas i).2.2.2.2.1) (fun i => (hmeas i).2.2.2.2.2)
  have hstep (i : Fin n) : |(∫ p, c i p * gap (v₁ i p) (v₂ i p) ∂ν) -
      ∫ p, c i p * gap (y₁ i p) (y₂ i p) ∂ν| ≤
        2 * ((∫ p, r i p * |v₁ i p - y₁ i p| ∂ν) +
             ∫ p, r i p * |v₂ i p - y₂ i p| ∂ν) := by
    rw [← integral_sub (hv i) (hy i)]
    refine abs_integral_le_integral_abs.trans ?_
    have hu₁ : Integrable (fun p => r i p * |v₁ i p - y₁ i p|) ν := by
      simpa using h₁ 1 i
    have hu₂ : Integrable (fun p => r i p * |v₂ i p - y₂ i p|) ν := by
      simpa using h₂ 1 i
    rw [← integral_add hu₁ hu₂, ← integral_const_mul]
    refine integral_mono (Integrable.abs ((hv i).sub (hy i))) ((hu₁.add hu₂).const_mul _) (fun p => ?_)
    obtain ⟨ha, hb, hc', hd⟩ := hunit i p
    rw [← mul_sub, abs_mul]
    have h := mul_le_mul (hc i p) (gap_lipschitz ha hb hc' hd)
      (abs_nonneg _) (hr i p).1
    linarith
  rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [div_le_iff₀ hn'] at hi₁ hi₂
  linarith

private theorem iid_squared_difference {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] {V : Z → ℝ} (hV : Measurable V) (hb : ∀ z, |V z| ≤ 1) :
    (∫ z : Z × Z, gap (V z.1) (V z.2) ∂(ν.prod ν)) =
      (∫ z, V z ^ 2 ∂ν) - (∫ z, V z ∂ν) ^ 2 := by
  let f : Z × Z → ℝ := fun z => V z.1 ^ 2
  let g : Z × Z → ℝ := fun z => V z.2 ^ 2
  let e : Z × Z → ℝ := fun z => V z.1 * V z.2
  have hf : Integrable f (ν.prod ν) := bounded_integrable
    ((hV.comp measurable_fst).pow_const 2).aemeasurable (C := 1)
    (Eventually.of_forall fun z => by rw [abs_pow]; nlinarith [hb z.1, abs_nonneg (V z.1)])
  have hg : Integrable g (ν.prod ν) := bounded_integrable
    ((hV.comp measurable_snd).pow_const 2).aemeasurable (C := 1)
    (Eventually.of_forall fun z => by rw [abs_pow]; nlinarith [hb z.2, abs_nonneg (V z.2)])
  have he : Integrable e (ν.prod ν) := bounded_integrable
    ((hV.comp measurable_fst).mul (hV.comp measurable_snd)).aemeasurable (C := 1)
    (Eventually.of_forall fun z => by
      rw [abs_mul]
      exact mul_le_one₀ (hb z.1) (abs_nonneg _) (hb z.2))
  have hEq : (fun z : Z × Z => gap (V z.1) (V z.2)) =
      fun z => ((f z + g z) - 2 * e z) / 2 := by
    funext z
    dsimp [gap, f, g, e]
    ring
  have ha : (∫ z, f z ∂ν.prod ν) = ∫ z, V z ^ 2 ∂ν := by
    rw [integral_fun_fst (fun z => V z ^ 2)]
    simp [Measure.real]
  have hc : (∫ z, g z ∂ν.prod ν) = ∫ z, V z ^ 2 ∂ν := by
    rw [integral_fun_snd (fun z => V z ^ 2)]
    simp [Measure.real]
  have hd : (∫ z, e z ∂ν.prod ν) = (∫ z, V z ∂ν) ^ 2 := by
    rw [integral_prod_mul V V, pow_two]
  rw [hEq, integral_div]
  change (∫ z, (f + g) z - 2 * e z ∂ν.prod ν) / 2 = _
  rw [integral_sub (hf.add hg) (he.const_mul 2)]
  change ((∫ z, f z + g z ∂ν.prod ν) - ∫ z, 2 * e z ∂ν.prod ν) / 2 = _
  rw [integral_add hf hg, integral_const_mul, ha, hc, hd]
  ring

private theorem weighted_kernel_variance {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Z) [IsMarkovKernel κ] {f : Z → ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ 1) {c : X → ℝ} (hc : Measurable c) {C : ℝ}
    (hC : ∀ x, |c x| ≤ C) :
    (∫ p : X × Z × Z, c p.1 * gap (f p.2.1) (f p.2.2) ∂(μ ⊗ₘ (κ ×ₖ κ))) =
      ∫ x, c x * ((∫ z, f z ^ 2 ∂κ x) - (∫ z, f z ∂κ x) ^ 2) ∂μ := by
  have hh : Measurable (fun p : X × Z × Z => c p.1 * gap (f p.2.1) (f p.2.2)) :=
    (hc.comp measurable_fst).mul (((((hf.comp measurable_fst).comp measurable_snd).sub
      ((hf.comp measurable_snd).comp measurable_snd)).pow_const 2).div_const 2)
  have hi : Integrable (fun p : X × Z × Z => c p.1 * gap (f p.2.1) (f p.2.2))
      (μ ⊗ₘ (κ ×ₖ κ)) := by
    refine bounded_integrable hh.aemeasurable (C := C * 2) (Eventually.of_forall fun p => ?_)
    have H : |f p.2.1 - f p.2.2| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hb p.2.1, hb p.2.2])
    have hgap : gap (f p.2.1) (f p.2.2) ≤ 2 := by
      unfold gap
      nlinarith [sq_abs (f p.2.1 - f p.2.2), abs_nonneg (f p.2.1 - f p.2.2)]
    have h0 : 0 ≤ gap (f p.2.1) (f p.2.2) := by unfold gap; positivity
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul (hC p.1) hgap h0 ((abs_nonneg _).trans (hC p.1))
  rw [Measure.integral_compProd hi]
  congr with x
  change (∫ z : Z × Z, c x * gap (f z.1) (f z.2) ∂(κ ×ₖ κ) x) = _
  rw [integral_const_mul, Kernel.prod_apply, iid_squared_difference (κ x) hf hb]

private theorem weight_prime_coordinates (seed : WindowSeed O η) {z t : ProfiniteInt}
    (h : ∀ p ∈ seed.primes, z p = t p) : seed.rho z = seed.rho t := by
  classical
  unfold WindowSeed.rho CodingWeightSpec.weight
  refine Finset.sum_congr rfl fun a ha => ?_
  have direction (z t : ProfiniteInt) (h : ∀ p ∈ seed.primes, z p = t p)
      (hz : ProfiniteInt.Divides a.val z) : ProfiniteInt.Divides a.val t := by
    obtain ⟨q, hq⟩ := (CodingWeight.divides_iff a z).mp hz
    apply (CodingWeight.divides_iff a t).mpr
    have hc (p : Nat.Primes) : ∃ v : ℤ_[p.val], (a.val : ℤ_[p.val]) * v = t p := by
      by_cases hp : p ∈ seed.primes
      · refine ⟨q p, ?_⟩
        exact (congrFun hq p).trans (h p hp)
      · have hn : ¬ p.val ∣ a.val := fun hd => hp (seed.divisor_primes a ha p hd)
        have hu : IsUnit (a.val : ℤ_[p.val]) := PadicInt.isUnit_iff.mpr
          (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd p.prop).mpr hn))
        obtain ⟨u, hu⟩ := hu
        refine ⟨(↑u⁻¹ : ℤ_[p.val]) * t p, ?_⟩
        rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    choose v hv using hc
    exact ⟨v, funext hv⟩
  have hd : ProfiniteInt.Divides a.val z ↔ ProfiniteInt.Divides a.val t :=
    ⟨direction z t h, direction t z (fun p hp => (h p hp).symm)⟩
  by_cases hz : ProfiniteInt.Divides a.val z
  · rw [if_pos hz, if_pos (hd.mp hz)]
    apply congrArg (fun r : ℝ => (a.val : ℝ) * seed.π₀.mass a * r)
    refine seed.wIn.dependsOn _ _ fun p hp => ?_
    apply congrArg (LocalUniformity.Compatible.valuation p.val)
    have hqz := congrFun (CodingWeight.mul_quotient a z hz) p
    have hqt := congrFun (CodingWeight.mul_quotient a t (hd.mp hz)) p
    have hn : (a.val : ℤ_[p.val]) ≠ 0 := Nat.cast_ne_zero.mpr a.property.ne'
    apply mul_left_cancel₀ hn
    exact hqz.trans ((h p hp).trans hqt.symm)
  · rw [if_neg hz, if_neg (fun ht => hz (hd.mpr ht))]

private theorem measurable_low_z (p : Nat.Primes) {R : ℝ} (hp : (p.val : ℝ) ≤ R) :
    Measurable[P.toPrefixData.lowPrimeInformation R] (fun x => P.z x p) := by
  refine Measurable.of_comap_le ?_
  exact le_sup_of_le_right
    (le_iSup (fun q : {q : Nat.Primes // (q.val : ℝ) ≤ R} =>
      MeasurableSpace.comap (fun x => P.z x q.val) inferInstance) ⟨p, hp⟩)

private theorem weight_readable (seed : WindowSeed O η) {R : ℝ} (hR : seed.F₀ ≤ R)
    (i : ℕ) :
    Measurable[P.toPrefixData.lowPrimeInformation R]
      (fun x => seed.rho (P.z x + (i : ProfiniteInt))) := by
  classical
  let g : Ω → ProfiniteInt := fun x p =>
    if p ∈ seed.primes then (P.z x + (i : ProfiniteInt)) p else 0
  have hg : Measurable[P.toPrefixData.lowPrimeInformation R] g := by
    let L := P.toPrefixData.lowPrimeInformation R
    letI : MeasurableSpace Ω := mΩ
    have hp' (p : Nat.Primes) : @Measurable Ω (PrimeIntegers p) L _ (fun x => g x p) := by
      by_cases hp : p ∈ seed.primes
      · have he : (fun x => g x p) = fun x => P.z x p + (i : ProfiniteInt) p := by
          funext x
          exact if_pos hp
        rw [he]
        exact (measurable_low_z (P := P) p ((seed.primes_le p hp).trans hR)).add_const _
      · have he : (fun x => g x p) = fun _ => (0 : PrimeIntegers p) :=
          funext fun _ => if_neg hp
        rw [he]
        exact measurable_const
    exact (@measurable_pi_iff Ω Nat.Primes PrimeIntegers L _ g).mpr hp'
  have he (x : Ω) : seed.rho (g x) = seed.rho (P.z x + (i : ProfiniteInt)) :=
    weight_prime_coordinates seed (fun p hp => if_pos hp)
  have hEq : seed.rho ∘ g = fun x => seed.rho (P.z x + (i : ProfiniteInt)) := funext he
  rw [← hEq]
  exact (CodingWeight.measurable_weight seed.π₀ seed.wIn).comp hg

private theorem measurable_test (H : ℕ) (C : ℝ) (q : (pool H C → WithTop ℤ) → Icc (0 : ℝ) 1) :
    Measurable (residueTest H C q) := by
  classical
  letI : MeasurableSpace (WithTop ℤ) := ⊤
  have hv (p : pool H C) : Measurable (CodingWeightSpec.valuation p.val) := by
    let f : ℕ → WithTop ℤ := fun n => ((n : ℤ) : WithTop ℤ)
    have hf : Measurable f := measurable_of_countable f
    have hn := hf.comp (CodingDraws.measurable_valuationNat p.val)
    have hm : MeasurableSet {z : ProfiniteInt | z p.val = 0} :=
      (measurable_pi_apply p.val) (measurableSet_singleton 0)
    let f' : ProfiniteInt → WithTop ℤ := {z : ProfiniteInt | z p.val = 0}.piecewise
      (fun _ => ⊤) (f ∘ CodingDrawsSpec.valuationNat p.val)
    have hf' : Measurable f' := measurable_const.piecewise hm hn
    have he : CodingWeightSpec.valuation p.val = f' := by
      ext z
      by_cases hz : z p.val = 0
      · have hzero : LocalUniformity.Compatible.valuation p.val.val 0 = ⊤ :=
          LocalUniformity.Compatible.Results.valuationZero _
        simp [Set.piecewise, f', hz, CodingWeightSpec.valuation, hzero]
      · simp [Set.piecewise, f', hz, f, CodingWeightSpec.valuation,
          CodingDraws.valuationNatCorrect p.val z hz]
    exact he ▸ hf'
  exact (measurable_of_countable (fun x => (q x : ℝ))).comp (measurable_pi_iff.mpr hv)

private theorem coefficient_readable (seed : WindowSeed O η) {H : ℕ} {C : ℝ}
    (hseed : seed.F₀ ≤ H) (hpool : CodingVersionsSpec.PoolReadable H C)
    (q : (pool H C → WithTop ℤ) → Icc (0 : ℝ) 1) (i : ℕ) :
    Measurable[P.toPrefixData.lowPrimeInformation (H : ℝ)]
      (coefficient seed (residueTest H C q) i) := by
  classical
  let L := P.toPrefixData.lowPrimeInformation (H : ℝ)
  letI : MeasurableSpace Ω := mΩ
  let g : Ω → ProfiniteInt := fun x p =>
    if (p.val : ℝ) ≤ H then (P.z x + (i : ProfiniteInt)) p else 0
  have hg : Measurable[L] g := by
    have hp (p : Nat.Primes) : @Measurable Ω (PrimeIntegers p) L _ (fun x => g x p) := by
      by_cases h : (p.val : ℝ) ≤ H
      · have he : (fun x => g x p) = fun x => P.z x p + (i : ProfiniteInt) p :=
          funext fun _ => if_pos h
        rw [he]
        exact (measurable_low_z (P := P) p h).add_const _
      · have he : (fun x => g x p) = fun _ => (0 : PrimeIntegers p) :=
          funext fun _ => if_neg h
        rw [he]
        exact measurable_const
    exact (@measurable_pi_iff Ω Nat.Primes PrimeIntegers L _ g).mpr hp
  have hQ : Measurable[L] (fun x => residueTest H C q (P.z x + (i : ProfiniteInt))) := by
    have he : residueTest H C q ∘ g = fun x =>
        residueTest H C q (P.z x + (i : ProfiniteInt)) := by
      funext x
      have hv : (fun p : pool H C => CodingWeightSpec.valuation p.val (g x)) =
          fun p => CodingWeightSpec.valuation p.val (P.z x + (i : ProfiniteInt)) := by
        funext p
        unfold CodingWeightSpec.valuation
        rw [show g x p.val = (P.z x + (i : ProfiniteInt)) p.val from
          if_pos (hpool p.val p.property)]
      exact congrArg (fun v => (q v : ℝ)) hv
    rw [← he]
    exact (measurable_test H C q).comp hg
  exact (weight_readable seed hseed i).mul (hQ.sub_const _)

private theorem revelation_le (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C)
    (s : ℝ) (hpool : CodingVersionsSpec.PoolReadable H C) :
    copyRevelation O H C a w s ≤
      P.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace ℝ) := by
  let m := P.toPrefixData.completedSpace
  letI : MeasurableSpace Ω := mΩ
  let mX := m.prod (inferInstance : MeasurableSpace ℝ)
  let L := P.toPrefixData.lowPrimeInformation (H : ℝ)
  letI : MeasurableSpace Ω := mΩ
  have hD : @Measurable Ω Ω m m (P.D a) := by
    intro A hA
    exact @NullMeasurableSet.preimage Ω Ω mΩ mΩ P.toPrefixData.reference
      P.toPrefixData.reference (P.D a) A hA (CodingObservable.dilation_nonsingular P a)
  have hinit : copyInitial P H ≤ mX := by
    have hL : L ≤ m := CodingModel.information_le_completed P.toPrefixData H
    have hf : @Measurable _ _ mX L (Prod.fst : Ω × ℝ → Ω) :=
      (@measurable_fst Ω ℝ m _).mono le_rfl hL
    have hg : @Measurable _ _ mX (copyInitial P H) (id : Ω × ℝ → Ω × ℝ) :=
      hf.prodMk (@measurable_snd Ω ℝ m _)
    simpa only [MeasurableSpace.comap_id] using hg.comap_le
  refine sup_le hinit (iSup_le fun j => Measurable.comap_le ?_)
  have hD' : @Measurable _ _ mX m (fun p : Ω × ℝ => P.D a p.1) := hD.comp measurable_fst
  let B : Type := Marks H C × ℝ × ℝ
  let mB : MeasurableSpace B := inferInstance
  let A : Set (Ω × B) := {x | j ∈ revealedIndices P H C x.2.1 x.1 x.2.2.1 x.2.2.2}
  have hA : @MeasurableSet (Ω × B) (L.prod mB) A := by
    have h : @Measurable _ Prop (L.prod mB) _ (fun x : Ω × B =>
        j ∈ revealedIndices P H C x.2.1 x.1 x.2.2.1 x.2.2.2) :=
      (CodingVersions.jointMeasurability O H C hpool).1 j
    have hEq : A = (fun x : Ω × B =>
        j ∈ revealedIndices P H C x.2.1 x.1 x.2.2.1 x.2.2.2) ⁻¹' {True} := by
      ext x
      exact ⟨eq_true, fun hx => (Set.mem_singleton_iff.mp hx).mpr trivial⟩
    exact hEq ▸ h (measurableSet_singleton True)
  have h₁ : @Measurable _ _ mX L (fun p : Ω × ℝ => P.D a p.1) :=
    hD'.mono le_rfl (CodingModel.information_le_completed P.toPrefixData H)
  have h₂ : @Measurable _ B mX mB (fun p : Ω × ℝ => (w, p.2, s)) :=
    measurable_const.prodMk ((@measurable_snd Ω ℝ m _).prodMk measurable_const)
  have hR : @MeasurableSet (Ω × ℝ) mX
      {p | j ∈ revealedIndices P H C w (P.D a p.1) p.2 s} :=
    (h₁.prodMk h₂) hA
  have hl : @Measurable _ ℝ mX _ (fun p : Ω × ℝ => letter O j (P.D a p.1)) :=
    (CodingObservable.letter_properties O j).1.measurable'.comp hD'
  change @Measurable _ _ mX inferInstance (reported O H C a w s j)
  exact Measurable.ite hR (measurable_inr.comp hl) measurable_const

/-- A Borel marginal on a prefix lifts to the common completion when the
sampling space is completed. -/
private theorem lift_prefix_marginal {Z : Type*} [mZ : MeasurableSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {f : Z → Ω × ℝ}
    (hf : MeasurePreserving f ν ((P.M unitCutoff).prod offsetLaw)) :
    let m : MeasurableSpace Z := eventuallyMeasurableSpace mZ (ae ν)
    let mX := P.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace ℝ)
    @MeasurePreserving Z _ m mX f (@Measure.completion Z mZ ν)
      (@Measure.prod Ω ℝ P.toPrefixData.completedSpace _
        (completedPrefix P.toPrefixData unitCutoff) offsetLaw) := by
  intro m mX
  letI : MeasurableSpace Z := mZ
  letI : MeasurableSpace (Ω × ℝ) := mΩ.prod inferInstance
  let μ := P.M unitCutoff
  let μp := μ.prod offsetLaw
  letI := P.probability unitCutoff
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  have hm₁ : @Measurable Z Ω m P.toPrefixData.completedSpace (Prod.fst ∘ f) := by
    intro E hE
    have h := (@NullMeasurableSet.mono_ac Ω mΩ _ _ E hE
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff))
    exact h.preimage ((Measure.quasiMeasurePreserving_fst).comp hf.quasiMeasurePreserving)
  have hm₂ : @Measurable Z ℝ m _ (Prod.snd ∘ f) :=
    (measurable_snd.comp hf.measurable).mono le_eventuallyMeasurableSpace le_rfl
  have hm : @Measurable _ _ m mX f := hm₁.prodMk hm₂
  refine @MeasurePreserving.mk _ _ m mX f (@Measure.completion Z mZ ν) _ hm ?_
  let dst := @Measure.prod Ω ℝ P.toPrefixData.completedSpace _
    (completedPrefix P.toPrefixData unitCutoff) offsetLaw
  have hfmap : @IsFiniteMeasure _ mX (@Measure.map _ _ m mX f
      (@Measure.completion Z mZ ν)) := by
    refine ⟨?_⟩
    rw [@Measure.map_apply Z (Ω × ℝ) m mX _ _ hm Set.univ MeasurableSet.univ]
    change ν Set.univ < ⊤
    exact measure_lt_top _ _
  refine @Measure.ext_prod Ω ℝ P.toPrefixData.completedSpace _
    (@Measure.map _ _ m mX f (@Measure.completion Z mZ ν)) dst hfmap (fun {A B} hA hB => ?_)
  have ha : NullMeasurableSet A μ :=
    NullMeasurableSet.mono_ac hA (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hab : NullMeasurableSet (A ×ˢ B) μp :=
    (Measure.nullMeasurableSet_prod (μ := μ) (ν := offsetLaw)).mpr
      (Or.inl ⟨ha, hB.nullMeasurableSet⟩)
  have hl := @Measure.map_apply Z (Ω × ℝ) m mX
    (@Measure.completion Z mZ ν) f hm (A ×ˢ B) (hA.prod hB)
  have hr : dst (A ×ˢ B) = μp (A ×ˢ B) := by
    dsimp only [dst, μp]
    rw [@Measure.prod_prod Ω ℝ P.toPrefixData.completedSpace _ _ offsetLaw _ A B,
      CodingSeed.completedPrefix_apply P.toPrefixData unitCutoff hA,
      @Measure.prod_prod Ω ℝ mΩ _ μ offsetLaw _ A B]
  calc
    _ = ν (f ⁻¹' (A ×ˢ B)) := hl
    _ = μp (A ×ˢ B) := by
      have hab' : NullMeasurableSet (A ×ˢ B) (Measure.map f ν) := by
        rw [hf.map_eq]
        exact hab
      have happly := Measure.map_apply₀ hf.measurable.aemeasurable hab' 
      rw [hf.map_eq] at happly
      exact happly.symm
    _ = _ := hr.symm

private theorem ae_prefix_iff (P : PrefixData Ω) (t : Cutoff) {p : Ω → Prop} :
    (∀ᵐ x ∂completedPrefix P t, p x) ↔ ∀ᵐ x ∂P.M t, p x := by
  let μ := P.M t
  let r := completedPrefix P t
  let m₀ := P.completedSpace
  letI : MeasurableSpace Ω := mΩ
  have h : mΩ ≤ m₀ := le_eventuallyMeasurableSpace
  let U := {x | ¬ p x}
  rw [ae_iff, ae_iff]
  change r U = 0 ↔ μ U = 0
  constructor
  · intro hn
    let B := @toMeasurable Ω m₀ r U
    have hB : MeasurableSet[m₀] B := @measurableSet_toMeasurable Ω m₀ r U
    exact measure_mono_null (@subset_toMeasurable Ω m₀ r U)
      ((CodingSeed.completedPrefix_apply P t hB).symm.trans
        ((@measure_toMeasurable Ω m₀ r U).trans hn))
  · intro hn
    have hU := subset_toMeasurable μ U
    have hZ : r (toMeasurable μ U) = 0 :=
      (CodingSeed.completedPrefix_apply P t (h _ (measurableSet_toMeasurable μ U))).trans
        ((measure_toMeasurable U).trans hn)
    exact measure_mono_null hU hZ

private theorem completed_integral (P : PrefixData Ω) (t : Cutoff) {f : Ω → ℝ}
    (hf : Measurable[P.completedSpace] f) :
    (∫ x, f x ∂completedPrefix P t) = ∫ x, f x ∂P.M t := by
  let m := P.completedSpace
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨g, hgm, hg⟩ := CodingModel.borel_version P (m := m) le_rfl
    (hf.mono le_eventuallyMeasurableSpace le_rfl)
  have he : f =ᵐ[P.M t] g := (CodingModel.prefix_absolutelyContinuous P t).ae_le hg
  have he' : f =ᵐ[completedPrefix P t] g := (ae_prefix_iff P t).mpr he
  have hm : @Measurable Ω Ω m mΩ id := measurable_id'' le_eventuallyMeasurableSpace
  have hmap : @MeasurePreserving Ω Ω m mΩ id (completedPrefix P t) (P.M t) := by
    refine @MeasurePreserving.mk Ω Ω m mΩ id (completedPrefix P t) (P.M t) hm ?_
    apply @Measure.ext Ω mΩ
    intro A hA
    rw [@Measure.map_apply Ω Ω m mΩ _ _ hm A hA]
    exact CodingSeed.completedPrefix_apply P t (le_eventuallyMeasurableSpace A hA)
  calc
    _ = ∫ x, g x ∂completedPrefix P t := integral_congr_ae he'
    _ = ∫ x, g x ∂P.M t := by
      have hmap' := @MeasurePreserving.map_eq Ω Ω m mΩ id _ _ hmap
      have hgm' : AEStronglyMeasurable g (@Measure.map Ω Ω m mΩ id (completedPrefix P t)) := by
        rw [hmap']
        exact hgm.aestronglyMeasurable
      have hInt := @integral_map Ω ℝ _ _ m (completedPrefix P t) Ω mΩ id
        (@Measurable.aemeasurable Ω Ω m mΩ id _ hm) g hgm'
      rw [hmap'] at hInt
      exact hInt.symm
    _ = _ := integral_congr_ae (Filter.EventuallyEq.symm he)

private theorem weight_mass (seed : WindowSeed O η) (i : ℕ) :
    (∫ x, seed.rho (P.z x + (i : ProfiniteInt)) ∂P.M unitCutoff) ≤ 1 := by
  let μ := P.M unitCutoff
  letI := P.probability unitCutoff
  have hz : μ.map P.z = ProfiniteInt.haar := by
    let f := fun x => (P.u x, P.z x)
    have hm : Measurable f := P.measurable_u.prodMk P.measurable_z
    change μ.map (Prod.snd ∘ f) = _
    rw [← Measure.map_map measurable_snd hm, P.joint_law, Measure.map_snd_prod]
    have h : uniformPrefix unitCutoff Set.univ = 1 := by
      simp [uniformPrefix, unitCutoff, ProbabilityTheory.cond, Real.volume_Ioc]
    rw [h, one_smul]
  have hT := (CodingObservable.shift_preserves P (i : ℤ)).1 unitCutoff
  have hρ : Measurable seed.rho := CodingWeight.measurable_weight seed.π₀ seed.wIn
  have hmap : μ.map (P.z ∘ shift P (i : ℤ)) = ProfiniteInt.haar := by
    rw [← Measure.map_map P.measurable_z hT.measurable, hT.map_eq, hz]
  calc
    _ = ∫ z, seed.rho z ∂ProfiniteInt.haar := by
      have hh : AEStronglyMeasurable seed.rho (μ.map (P.z ∘ shift P (i : ℤ))) := by
        rw [hmap]
        exact hρ.aestronglyMeasurable
      have h := integral_map (μ := μ) (P.measurable_z.comp hT.measurable).aemeasurable hh
      rw [hmap] at h
      simpa only [Function.comp_apply, z_shift_nat] using h.symm
    _ ≤ 1 := (CodingBounds.integral_weight seed.π₀ seed.wIn).1.trans_le
      (CodingBounds.integral_weight seed.π₀ seed.wIn).2

private theorem shared_real {X Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {L : MeasurableSpace X} {b x : Z → X}
    (hs : ∀ A, MeasurableSet[L] A → x ⁻¹' A =ᵐ[ν] b ⁻¹' A)
    {f : X → ℝ} (hf : Measurable[L] f) :
    f ∘ x =ᵐ[ν] f ∘ b := by
  classical
  have h (n : ℕ) := hs _ (hf (measurableSet_natGeneratingSequence (α := ℝ) n))
  filter_upwards [ae_all_iff.mpr h] with p hp
  apply injective_mapNatBool ℝ
  funext n
  change decide (f (x p) ∈ natGeneratingSequence ℝ n) =
    decide (f (b p) ∈ natGeneratingSequence ℝ n)
  exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (hp n)

private theorem copied_replacement {Z : Type*} [mZ : MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (seed : WindowSeed O η) {Q : ProfiniteInt → ℝ}
    (hQ : Measurable Q) (hQbounds : ∀ z, Q z ∈ Icc (0 : ℝ) 1) (b x₁ x₂ : Z → Ω)
    (hb : @MeasurePreserving _ _ mZ P.toPrefixData.completedSpace b ν
      (completedPrefix P.toPrefixData unitCutoff))
    (hx : ∀ x ∈ ({x₁, x₂} : Set (Z → Ω)),
      @MeasurePreserving _ _ mZ P.toPrefixData.completedSpace x ν
        (completedPrefix P.toPrefixData unitCutoff) ∧
      ∀ A, MeasurableSet[P.toPrefixData.lowPrimeInformation seed.F₀] A →
        x ⁻¹' A =ᵐ[ν] b ⁻¹' A) :
    |(∑ i : Fin seed.n, ∫ p, coefficient seed Q i.val (b p) *
        gap (word O seed.n (x₁ p) i) (word O seed.n (x₂ p) i) ∂ν) / (seed.n : ℝ) -
     (∑ i : Fin seed.n, ∫ p, coefficient seed Q i.val (b p) *
        gap (seed.Y (x₁ p) i) (seed.Y (x₂ p) i) ∂ν) / (seed.n : ℝ)| ≤ 4 * Real.sqrt η := by
  let m := P.toPrefixData.completedSpace
  letI : MeasurableSpace Ω := mΩ
  let μ := completedPrefix P.toPrefixData unitCutoff
  let R (i : Fin seed.n) (x : Ω) := seed.rho (P.z x + (i.val : ProfiniteInt))
  have hR (i : Fin seed.n) : Measurable[m] (R i) :=
    (weight_readable seed le_rfl i.val).mono
      (CodingModel.information_le_completed P.toPrefixData seed.F₀) le_rfl
  have hC (i : Fin seed.n) : Measurable[m] (coefficient seed Q i.val) :=
    (coeff_measurable seed hQ i.val).mono le_eventuallyMeasurableSpace le_rfl
  have hV (i : Fin seed.n) : Measurable[m] (fun x => word O seed.n x i) :=
    (CodingObservable.letter_properties O (i.val : ℤ)).1.measurable'
  have hY : Measurable[m] seed.Y := by
    intro E hE
    obtain ⟨A, hA, hEq⟩ := seed.decoder_readable hE
    exact NullMeasurableSet.congr
      (CodingSeed.decoderInformation_le_completed P.toPrefixData seed.F₀ seed.message
        seed.message_readable A hA) hEq.symm
  have hy (i : Fin seed.n) : Measurable[m] (fun x => seed.Y x i) :=
    (measurable_pi_apply i).comp hY
  have hi {x : Z → Ω} (hm : @MeasurePreserving _ _ mZ m x ν μ)
      {f : Ω → ℝ} (hf : Measurable[m] f) :
      (∫ p, f (x p) ∂ν) = ∫ p, f p ∂P.M unitCutoff := by
    have hmp := @MeasurePreserving.measurable _ _ mZ m _ _ _ hm
    have hmap := @MeasurePreserving.map_eq _ _ mZ m _ _ _ hm
    have hmeas : @AEStronglyMeasurable Ω ℝ _ m m f (@Measure.map _ _ mZ m x ν) := by
      rw [hmap]
      letI : MeasurableSpace Ω := m
      exact hf.aestronglyMeasurable
    have h := @integral_map Z ℝ _ _ mZ ν Ω m x
      (@Measurable.aemeasurable _ _ mZ m x ν hmp) f hmeas
    rw [hmap] at h
    exact h.symm.trans (completed_integral P.toPrefixData unitCutoff hf)
  have hInt (x : Z → Ω) (h : x ∈ ({x₁, x₂} : Set _)) :
      (∑ i : Fin seed.n, ∫ p, R i (b p) * |word O seed.n (x p) i - seed.Y (x p) i| ^ 2 ∂ν)
        / (seed.n : ℝ) ≤ η := by
    obtain ⟨hp, hs⟩ := hx x h
    have hEq (i : Fin seed.n) : (∫ p, R i (b p) *
        |word O seed.n (x p) i - seed.Y (x p) i| ^ 2 ∂ν) =
        ∫ y, R i y * |word O seed.n y i - seed.Y y i| ^ 2 ∂P.M unitCutoff := by
      have hsh := shared_real hs (weight_readable seed le_rfl i.val)
      refine (integral_congr_ae (hsh.symm.mono fun p hp => ?_)).trans
        (hi hp ((hR i).mul ((continuous_abs.measurable.comp ((hV i).sub (hy i))).pow_const 2)))
      exact congrArg (fun r => r * |word O seed.n (x p) i - seed.Y (x p) i| ^ 2) hp
    simp only [hEq]
    exact seed.error_le
  obtain ⟨hx₁, _⟩ := hx x₁ (Set.mem_insert _ _)
  obtain ⟨hx₂, _⟩ := hx x₂ (Set.mem_insert_of_mem _ rfl)
  have hb' := @MeasurePreserving.measurable _ _ mZ m _ _ _ hb
  have hx₁' := @MeasurePreserving.measurable _ _ mZ m _ _ _ hx₁
  have hx₂' := @MeasurePreserving.measurable _ _ mZ m _ _ _ hx₂
  refine replacement_bound seed.n_pos seed.eta_pos
    (fun i p => R i (b p)) (fun i p => coefficient seed Q i.val (b p))
    (fun i p => word O seed.n (x₁ p) i) (fun i p => word O seed.n (x₂ p) i)
    (fun i p => seed.Y (x₁ p) i) (fun i p => seed.Y (x₂ p) i)
    (fun i p => seed.weight_bounds _) ?_ ?_ ?_ ?_
    (hInt x₁ (Set.mem_insert _ _)) (hInt x₂ (Set.mem_insert_of_mem _ rfl))
  · intro i p
    let z := P.z (b p) + (i.val : ProfiniteInt)
    change |seed.rho z * (Q z - ∫ z', Q z' ∂ProfiniteInt.haar)| ≤ seed.rho z
    have h₀ : 0 ≤ ∫ z, Q z ∂ProfiniteInt.haar := integral_nonneg fun z => (hQbounds z).1
    have h₁ : (∫ z, Q z ∂ProfiniteInt.haar) ≤ 1 := by
      letI := ProfiniteInt.haar_probability
      have hh := norm_integral_le_of_norm_le_const (μ := ProfiniteInt.haar)
        (f := Q) (C := 1) (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hQbounds z).1]
          exact (hQbounds z).2)
      simpa [Measure.real, Real.norm_eq_abs, abs_of_nonneg h₀] using hh
    have hdiff : |Q z - ∫ z', Q z' ∂ProfiniteInt.haar| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hQbounds z).1], by linarith [(hQbounds z).2]⟩
    have hn : 0 ≤ seed.rho z := (seed.weight_bounds z).1
    rw [abs_mul, abs_of_nonneg hn]
    simpa using mul_le_mul_of_nonneg_left hdiff hn
  · intro i
    exact ⟨((hR i).comp hb').aemeasurable, ((hC i).comp hb').aemeasurable,
      ((hV i).comp hx₁').aemeasurable, ((hV i).comp hx₂').aemeasurable,
      ((hy i).comp hx₁').aemeasurable, ((hy i).comp hx₂').aemeasurable⟩
  · exact fun i p => ⟨(CodingObservable.letter_properties O (i.val : ℤ)).2.2 _,
      (CodingObservable.letter_properties O (i.val : ℤ)).2.2 _,
      seed.word_bound _ _, seed.word_bound _ _⟩
  · intro i
    rw [hi hb (hR i)]
    exact weight_mass seed i.val

open private le_aeClosure closure_sup from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport

private theorem readable_seed_message (seed : WindowSeed O η) :
    Measurable[P.toPrefixData.completedSpace] seed.message := by
  intro E hE
  obtain ⟨A, hA, hEq⟩ := seed.message_readable hE
  exact NullMeasurableSet.congr hA hEq.symm

private theorem copied_seed_information {Z : Type*} [mZ : MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] (seed : WindowSeed O η)
    (b x₁ x₂ : Z → Ω)
    (hb : @MeasurePreserving _ _ mZ P.toPrefixData.completedSpace b ν
      (completedPrefix P.toPrefixData unitCutoff))
    (hx : ∀ x ∈ ({x₁, x₂} : Set (Z → Ω)),
      @MeasurePreserving _ _ mZ P.toPrefixData.completedSpace x ν
        (completedPrefix P.toPrefixData unitCutoff) ∧
      ∀ A, MeasurableSet[P.toPrefixData.lowPrimeInformation seed.F₀] A →
        x ⁻¹' A =ᵐ[ν] b ⁻¹' A) :
    let G := (P.toPrefixData.lowPrimeInformation seed.F₀).comap b
    let B := fun p => (seed.message (x₁ p), seed.message (x₂ p))
    @ApEntropyDefsSpec.conditionalEntropyReal _ _ mZ ν G B ≤ 2 * seed.K₀ ∧
      (∀ i : Fin seed.n,
        ∃ f : Z → ℝ, Measurable[G ⊔ MeasurableSpace.comap B inferInstance] f ∧
          (fun p => gap (seed.Y (x₁ p) i) (seed.Y (x₂ p) i)) =ᵐ[ν] f) := by
  classical
  intro G B
  letI : MeasurableSpace Z := mZ
  let m := P.toPrefixData.completedSpace
  letI : MeasurableSpace Ω := mΩ
  let μ := completedPrefix P.toPrefixData unitCutoff
  letI : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability P.toPrefixData unitCutoff
  let L := P.toPrefixData.lowPrimeInformation seed.F₀
  letI : MeasurableSpace Ω := mΩ
  have hL : L ≤ m := CodingModel.information_le_completed P.toPrefixData seed.F₀
  have hG : G ≤ mZ := (comap_mono hL).trans
    (@Measurable.comap_le _ _ mZ m b (@MeasurePreserving.measurable _ _ mZ m _ _ _ hb))
  have hC : Measurable[m] seed.message := readable_seed_message seed
  have hx1 := hx x₁ (Set.mem_insert _ _)
  have hx2 := hx x₂ (Set.mem_insert_of_mem _ rfl)
  have hC₁ : Measurable (seed.message ∘ x₁) := hC.comp
    (@MeasurePreserving.measurable _ _ mZ m _ _ _ hx1.1)
  have hC₂ : Measurable (seed.message ∘ x₂) := hC.comp
    (@MeasurePreserving.measurable _ _ mZ m _ _ _ hx2.1)
  refine ⟨?_, ?_⟩
  · have h1 := @entropy_shared Ω Z (Fin seed.alphabetSize) m mZ _ _ _ μ ν _ _
      L hL x₁ b hx1.1 hb hx1.2 seed.message hC
    have h2 := @entropy_shared Ω Z (Fin seed.alphabetSize) m mZ _ _ _ μ ν _ _
      L hL x₂ b hx2.1 hb hx2.2 seed.message hC
    have he := ApEntropy.conditionalSubadditivity ν hG hC₁ hC₂
    change @ApEntropyDefsSpec.conditionalEntropy _ _ mZ ν G B ≤ _ at he
    rw [h1, h2] at he
    have ht := @OrdinaryV89.conditionalEntropy_ne_top_of_finite (Fin seed.alphabetSize)
      Ω _ m μ _ L seed.message
    change (@ApEntropyDefsSpec.conditionalEntropy _ _ mZ ν G B).toReal ≤
      2 * (@ApEntropyDefsSpec.conditionalEntropy _ _ m μ L seed.message).toReal
    rw [two_mul, ← ENNReal.toReal_add ht ht]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht, ht⟩) he
  · intro i
    let G' := G ⊔ MeasurableSpace.comap B inferInstance
    letI : MeasurableSpace Z := mZ
    have hV (x : Z → Ω) (h : x ∈ ({x₁, x₂} : Set _)) :
        EventuallyMeasurable G' (ae ν) (fun p => seed.Y (x p) i) := by
      obtain ⟨hm, hs⟩ := hx x h
      have hm' : QuasiMeasurePreserving x ν μ := @MeasurePreserving.quasiMeasurePreserving
        _ _ mZ m _ _ _ hm
      have hLow : L.comap x ≤ eventuallyMeasurableSpace G (ae ν) := by
        rintro _ ⟨E, hE, rfl⟩
        exact ⟨b ⁻¹' E, ⟨E, hE, rfl⟩, hs E hE⟩
      have hMsg : MeasurableSpace.comap (seed.message ∘ x) inferInstance ≤
          MeasurableSpace.comap B inferInstance := by
        rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using h :
          x = x₁ ∨ x = x₂) with rfl | rfl
        · exact Measurable.comap_le (measurable_fst.comp (comap_measurable B))
        · exact Measurable.comap_le (measurable_snd.comp (comap_measurable B))
      have hj : MeasurableSpace.comap x (decoderInformation P.toPrefixData seed.F₀ seed.message) ≤
          eventuallyMeasurableSpace G' (ae ν) := by
        rw [decoderInformation, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
        exact sup_le (hLow.trans (fun A ⟨E, hE, hEq⟩ => ⟨E, (show G ≤ G' from le_sup_left) E hE, hEq⟩))
          ((hMsg.trans le_sup_right).trans le_eventuallyMeasurableSpace)
      intro E hE
      have hh := seed.decoder_readable ((measurable_pi_apply i) hE)
      obtain ⟨A, hA, he⟩ := hh
      obtain ⟨U, hU, hu⟩ := hj (x ⁻¹' A) ⟨A, hA, rfl⟩
      exact ⟨U, hU, (hm'.preimage_ae_eq ((ae_prefix_iff P.toPrefixData unitCutoff).mpr
        ((CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).ae_le he))).trans hu⟩
    obtain ⟨f₁, hm₁, he₁⟩ := @readable_real_version Z mZ ν G' _ (hV x₁ (Set.mem_insert _ _))
    obtain ⟨f₂, hm₂, he₂⟩ := @readable_real_version Z mZ ν G' _
      (hV x₂ (Set.mem_insert_of_mem _ rfl))
    exact ⟨fun x => gap (f₁ x) (f₂ x), ((hm₁.sub hm₂).pow_const 2).div_const _,
      (he₁.and he₂).mono fun x h => congrArg₂ gap h.1 h.2⟩

theorem sampling : SamplingStatement := by
  intro Ω mΩ P O H C a w s hpool X mX μ F
  let m := mX.prod (mΩ.prod mΩ)
  let m₀ := P.toPrefixData.completedSpace
  letI : MeasurableSpace Ω := mΩ
  let r : @Measure Ω m₀ := completedPrefix P.toPrefixData unitCutoff
  letI : IsProbabilityMeasure r := CodingSeed.completedPrefix_probability P.toPrefixData unitCutoff
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (@Measure.prod Ω ℝ m₀ _ r offsetLaw))
  have hF : F ≤ mX := revelation_le H C a w s hpool
  have hm₀ : mΩ ≤ m₀ := le_eventuallyMeasurableSpace
  have hW : @Measurable X Ω mX mΩ Prod.fst :=
    Measurable.mono measurable_fst le_rfl hm₀
  letI : StandardBorelSpace Ω := CodingModel.standardBorel P.toPrefixData
  obtain ⟨κ, hκ, hLaw, _⟩ := @ApDisintegration.conditionalLaw X Ω mX mΩ _ μ _ F hF
    Prod.fst hW.aemeasurable
  let J : @Measurable X X mX F id := measurable_id'' hF
  let τ : @Measure (X × Ω × Ω) m := μ ⊗ₘ Kernel.comap (κ ×ₖ κ) id J
  letI : IsProbabilityMeasure τ := inferInstanceAs
    (IsProbabilityMeasure (μ ⊗ₘ Kernel.comap (κ ×ₖ κ) id J))
  let mc : MeasurableSpace (X × Ω × Ω) := eventuallyMeasurableSpace m (ae τ)
  letI : MeasurableSpace (X × Ω × Ω) := m
  letI : MeasurableSpace X := mX
  let b : X × Ω × Ω → X := Prod.fst
  let x₁ : X × Ω × Ω → Ω := fun p => p.2.1
  let x₂ : X × Ω × Ω → Ω := fun p => p.2.2
  obtain ⟨hb, hprod, hproj⟩ := projection_laws μ hF Prod.fst hW κ hLaw
  have hId : @MeasurePreserving _ _ mc m id τ.completion τ := by
    have hm : @Measurable _ _ mc m id := measurable_id'' le_eventuallyMeasurableSpace
    refine @MeasurePreserving.mk _ _ mc m id τ.completion τ hm ?_
    ext A hA
    rw [@Measure.map_apply _ _ mc m τ.completion id hm A hA]
    rfl
  have hidm := @MeasurePreserving.measurable _ _ mc m _ _ _ hId
  have hidp := @MeasurePreserving.map_eq _ _ mc m _ _ _ hId
  have hbc : @MeasurePreserving _ _ mc mX b τ.completion μ :=
    @MeasurePreserving.comp _ _ _ mc m mX _ _ _ _ _ hb hId
  have hproj' (x' : X × Ω × Ω → Ω) (hx' : x' ∈ ({x₁, x₂} : Set _)) :
     @MeasurePreserving _ _ m (mΩ.prod inferInstance)
      (fun p => (x' p, (b p).2)) τ ((P.M unitCutoff).prod offsetLaw) ∧
     ∀ A, MeasurableSet[P.toPrefixData.lowPrimeInformation (H : ℝ)] A →
      x' ⁻¹' A =ᵐ[τ] (Prod.fst ∘ b) ⁻¹' A := by
    have hxm : @Measurable _ Ω m mΩ x' := by
      rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hx' :
          x' = x₁ ∨ x' = x₂) with rfl | rfl
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
    have hFst : @Measurable X ℝ F _ Prod.snd :=
      (measurable_snd : @Measurable _ _ (copyInitial P H) _ Prod.snd).mono le_sup_left le_rfl
    have hBF : @Measurable _ X m F b := (measurable_id'' hF).comp hb.measurable
    have hcast : @Measurable Ω Ω m₀ mΩ id := measurable_id'' hm₀
    have heq : @Measure.map _ _ m (F.prod mΩ) (fun p => (b p, x' p)) τ =
       @Measure.map _ _ mX (F.prod mΩ) (fun p : X => (p, p.1)) μ := hproj x' hx'
    have hObs : @Measurable (X × Ω) (Ω × ℝ) (F.prod mΩ) (mΩ.prod inferInstance)
        (fun p => (p.2, p.1.2)) := measurable_snd.prodMk (hFst.comp measurable_fst)
    have hMarg : @MeasurePreserving _ _ m (mΩ.prod inferInstance)
        (fun p => (x' p, (b p).2)) τ ((P.M unitCutoff).prod offsetLaw) := by
      refine @MeasurePreserving.mk _ _ m (mΩ.prod inferInstance) _ _ _
        (hxm.prodMk (hFst.comp hBF)) ?_
      have hm₁ : @Measurable _ _ m (F.prod mΩ) (fun p => (b p, x' p)) :=
        hBF.prodMk hxm
      have hm₂ : @Measurable _ _ mX (F.prod mΩ) (fun p : X => (p, p.1)) :=
        (measurable_id'' hF).prodMk hW
      have hm := @Measure.map_map _ _ _ m (F.prod mΩ) (mΩ.prod inferInstance)
        τ _ _ hObs hm₁
      change _ = @Measure.map _ _ m (mΩ.prod inferInstance) (fun p => (x' p, (b p).2)) τ at hm
      rw [← hm, heq, @Measure.map_map _ _ _ mX (F.prod mΩ) (mΩ.prod inferInstance)
        μ _ _ hObs hm₂]
      change @Measure.map _ _ mX (mΩ.prod inferInstance) (Prod.map id id) μ = _
      rw [← @Measure.map_prod_map Ω Ω ℝ m₀ mΩ _ ℝ _ id id r offsetLaw _ hcast measurable_id,
        @Measure.map_id ℝ _ offsetLaw]
      congr 1
      ext A hA
      rw [Measure.map_apply hcast hA]
      exact CodingSeed.completedPrefix_apply P.toPrefixData unitCutoff (hm₀ A hA)
    refine ⟨hMarg, ?_⟩
    intro A hA
    have hAr : MeasurableSet[m₀] A := CodingModel.information_le_completed P.toPrefixData H _ hA
    obtain ⟨E, hE, he⟩ := hAr
    have hAread : @MeasurableSet X F (Prod.fst ⁻¹' A) := by
      apply show copyInitial P H ≤ F from le_sup_left
      exact (@measurable_fst Ω ℝ (P.toPrefixData.lowPrimeInformation ↑H) _) hA
    have hgraph : @MeasurableSet (X × Ω) (F.prod mΩ)
        {p | p.2 ∈ E ↔ p.1.1 ∈ A} := by
      have he₁ := @measurable_snd X Ω F mΩ E hE
      have he₂ := @measurable_fst X Ω F mΩ (Prod.fst ⁻¹' A) hAread
      have heq' : {p : X × Ω | p.2 ∈ E ↔ p.1.1 ∈ A} =
          (Prod.snd ⁻¹' E ∩ Prod.fst ⁻¹' (Prod.fst ⁻¹' A)) ∪
            ((Prod.snd ⁻¹' E)ᶜ ∩ (Prod.fst ⁻¹' (Prod.fst ⁻¹' A))ᶜ) := by
        ext p
        simp [iff_iff_and_or_not_and_not]
      rw [heq']
      exact (he₁.inter he₂).union (he₁.compl.inter he₂.compl)
    have heμ : ∀ᵐ p ∂μ, p.1 ∈ E ↔ p.1 ∈ A := by
      have he' : A =ᵐ[r] E := (ae_prefix_iff P.toPrefixData unitCutoff).mpr
        ((CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).ae_le he)
      exact (@Measure.quasiMeasurePreserving_fst Ω ℝ m₀ _ r offsetLaw).ae
        (he'.mono fun x hx => Iff.of_eq hx.symm)
    have heτ : ∀ᵐ p ∂τ, x' p ∈ E ↔ (b p).1 ∈ A := by
      have mp : @AEMeasurable _ _ (F.prod mΩ) m (fun p => (b p, x' p)) τ :=
        @Measurable.aemeasurable _ _ m (F.prod mΩ) _ τ (hBF.prodMk hxm)
      have mm : @AEMeasurable _ _ (F.prod mΩ) mX (fun p : X => (p, p.1)) μ :=
        @Measurable.aemeasurable _ _ mX (F.prod mΩ) _ μ ((measurable_id'' hF).prodMk hW)
      exact (@ae_map_iff _ _ m (F.prod mΩ) τ _ mp _ hgraph).mp
        (heq.symm ▸ (@ae_map_iff _ _ mX (F.prod mΩ) μ _ mm _ hgraph).mpr heμ)
    have hp : @MeasurePreserving _ _ m mΩ x' τ (P.M unitCutoff) :=
      @MeasurePreserving.comp _ _ _ m (mΩ.prod inferInstance) mΩ _ _ _ _ _
        (measurePreserving_fst (ν := offsetLaw)) hMarg
    have hEτ := hp.quasiMeasurePreserving.ae
      ((CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).ae_le he)
    filter_upwards [heτ, hEτ] with p hp hp'
    exact propext ((Iff.of_eq hp').trans hp)
  refine ⟨mc, τ.completion, ⟨(Measure.completion_apply τ _).trans measure_univ⟩,
    hbc, ?_, ?_⟩
  · intro x' hx'
    obtain ⟨hmx, hshared⟩ := hproj' x' hx'
    exact ⟨lift_prefix_marginal hmx, hshared⟩
  · refine ⟨κ, hκ, hLaw, ?_⟩
    -- Completion has the same values on the existing sigma-algebra.
    unfold ApDisintegration.Specs.Disintegrates at hprod ⊢
    have hB : @Measurable _ X m F b := (measurable_id'' hF).comp hb.measurable
    have hm₁ : @Measure.map _ _ mc F b τ.completion = @Measure.map _ _ m F b τ := by
      have hh := @Measure.map_map _ _ _ mc m F τ.completion b id hB hidm
      change _ = @Measure.map _ _ mc F b τ.completion at hh
      rw [← hh, hidp]
    have hm₃ : @Measure.map _ _ mc (F.prod (mΩ.prod mΩ)) (fun p => (b p, p.2)) τ.completion =
        @Measure.map _ _ m (F.prod (mΩ.prod mΩ)) (fun p => (b p, p.2)) τ := by
      have hp := hB.prodMk (@measurable_snd X (Ω × Ω) mX (mΩ.prod mΩ))
      have hh := @Measure.map_map _ _ _ mc m (F.prod (mΩ.prod mΩ))
        τ.completion (fun p => (b p, p.2)) id hp hidm
      change _ = @Measure.map _ _ mc (F.prod (mΩ.prod mΩ)) (fun p => (b p, p.2)) τ.completion at hh
      rw [← hh, hidp]
    rw [hm₁, hm₃]
    exact hprod

theorem decodedCopies : DecodedCopiesStatement := by
  intro Ω mΩ P O η seed H C a w s q _ hseed hpool _ X mX μ F Q
  let m₀ := P.toPrefixData.completedSpace
  letI : MeasurableSpace Ω := mΩ
  let r : @Measure Ω m₀ := completedPrefix P.toPrefixData unitCutoff
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  obtain ⟨m, ν, hν, hb, hx, hκ⟩ := sampling (O := O) H C a w s hpool
  let Z := X × Ω × Ω
  letI : MeasurableSpace Z := m
  let b : Z → X := Prod.fst
  let x₁ : Z → Ω := fun p => p.2.1
  let x₂ : Z → Ω := fun p => p.2.2
  have hMarg : @MeasurePreserving X Ω mX m₀ Prod.fst μ r :=
    @measurePreserving_fst Ω ℝ m₀ _ r offsetLaw _
  have hb' : @MeasurePreserving Z Ω m m₀ (Prod.fst ∘ b) ν r :=
    @MeasurePreserving.comp _ _ _ m mX m₀ _ _ _ _ _ hMarg hb
  have hx' : ∀ x' ∈ ({x₁, x₂} : Set (Z → Ω)),
      @MeasurePreserving Z Ω m m₀ x' ν r ∧
      ∀ A, MeasurableSet[P.toPrefixData.lowPrimeInformation seed.F₀] A →
        x' ⁻¹' A =ᵐ[ν] (Prod.fst ∘ b) ⁻¹' A := by
    intro x' h
    obtain ⟨h₁, h₂⟩ := hx x' h
    exact ⟨@MeasurePreserving.comp _ _ _ m mX m₀ _ _ _ _ _ hMarg h₁,
      fun A hA => h₂ A (CodingInvariant.lowPrimeMonotone P.toPrefixData hseed A hA)⟩
  have hQ : Measurable Q := measurable_test H C q
  have hQb (z : ProfiniteInt) : Q z ∈ Icc (0 : ℝ) 1 := (q _).property
  exact ⟨m, ν, hν, hb, hx, hκ,
    copied_replacement ν seed hQ hQb (Prod.fst ∘ b) x₁ x₂ hb' hx',
    copied_seed_information ν seed (Prod.fst ∘ b) x₁ x₂ hb' hx'⟩

private theorem setIntegral_fst_sections {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V] {r : Measure U} {τ : Measure V}
    [IsProbabilityMeasure r] [IsProbabilityMeasure τ]
    {S : Set (U × V)} (hS : MeasurableSet S) {g : U → ℝ} (hg : Integrable g r) :
    ∫ p in S, g p.1 ∂r.prod τ = ∫ t, ∫ x in (fun x => (x, t)) ⁻¹' S, g x ∂r ∂τ := by
  rw [← integral_indicator hS]
  have h : Integrable (fun p : U × V => g p.1) (r.prod τ) :=
    (measurePreserving_fst (μ := r) (ν := τ)).integrable_comp_of_integrable hg
  rw [integral_prod_symm _ (h.indicator hS)]
  congr with t
  rw [← integral_indicator (hS.preimage measurable_prodMk_right)]
  congr with x

private theorem condExp_fst_product {U V : Type*} [mU : MeasurableSpace U] [mV : MeasurableSpace V]
    {r : Measure U} {τ : Measure V} [IsProbabilityMeasure r] [IsProbabilityMeasure τ]
    {J : MeasurableSpace U} (hJ : J ≤ mU) {g : U → ℝ}
    (hg : Integrable g r) :
    let μ := @Measure.prod U V mU mV r τ
    (fun p : U × V => r[g | J] p.1) =ᵐ[μ]
      μ[(fun p : U × V => g p.1) | J.prod mV] := by
  intro μ
  let M := J.prod mV
  letI : MeasurableSpace U := mU
  have hM : M ≤ (mU.prod mV) := by
    change J.comap Prod.fst ⊔ mV.comap Prod.snd ≤ mU.comap Prod.fst ⊔ mV.comap Prod.snd
    exact sup_le_sup (MeasurableSpace.comap_mono hJ) le_rfl
  have hind := measurePreserving_fst (μ := r) (ν := τ)
  refine ae_eq_condExp_of_forall_setIntegral_eq hM (hind.integrable_comp_of_integrable hg)
    (fun _ _ _ => (hind.integrable_comp_of_integrable integrable_condExp).integrableOn) ?_ ?_
  · intro S hS _
    rw [setIntegral_fst_sections (hM S hS) integrable_condExp, setIntegral_fst_sections (hM S hS) hg]
    congr with t
    exact setIntegral_condExp hJ hg (hS.preimage (@measurable_prodMk_right U V J _ t))
  · exact (stronglyMeasurable_condExp.comp_measurable (@measurable_fst U V J _)).aestronglyMeasurable

private theorem weighted_condExp_integral {U : Type*} [mU : MeasurableSpace U]
    {r : Measure U} [IsFiniteMeasure r] {J : MeasurableSpace U} (hJ : J ≤ mU)
    {c g : U → ℝ} (hc : Measurable[J] c) (hg : Integrable g r)
    {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    ∫ x, c x * r[g | J] x ∂r = ∫ x, c x * g x ∂r := by
  letI : MeasurableSpace U := mU
  have hi : Integrable (fun x => c x * g x) r := by
    have hcm : AEStronglyMeasurable c r := (hc.mono hJ le_rfl).aestronglyMeasurable
    exact hg.bdd_mul hcm (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  have he := condExp_mul_of_stronglyMeasurable_left hc.stronglyMeasurable hi hg
  exact (integral_congr_ae he.symm).trans (integral_condExp hJ)

private theorem measurable_inter_iff_comap_subtype {U : Type*} {J : MeasurableSpace U}
    {E : Set U} (hE : MeasurableSet[J] E) (T : Set U) :
    MeasurableSet[J] (E ∩ T) ↔
      MeasurableSet[J.comap (Subtype.val : E → U)] (Subtype.val ⁻¹' T) := by
  constructor
  · intro h
    refine ⟨E ∩ T, h, ?_⟩
    ext x
    simp [x.property]
  · rintro ⟨S, hS, he⟩
    have heq : E ∩ T = E ∩ S := by
      ext x
      by_cases hx : x ∈ E
      · exact and_congr_right fun _ =>
          (Set.ext_iff.mp he ⟨x, hx⟩).symm
      · simp [hx]
    rw [heq]
    exact hE.inter hS

private theorem selected_trace {U : Type*} (I : MeasurableSpace U)
    (L : ℤ → U → ℝ) (S : U → Finset ℤ) (A : Finset ℤ) :
    let E := S ⁻¹' {A}
    let R := fun (j : ℤ) (x : U) =>
      if j ∈ S x then Sum.inr (L j x) else (Sum.inl () : Unit ⊕ ℝ)
    let J := I ⊔ ⨆ j : ℤ, MeasurableSpace.comap (R j) inferInstance
    let K := I ⊔ ⨆ j : A, MeasurableSpace.comap (L j.val) inferInstance
    J.comap (Subtype.val : E → U) = K.comap (Subtype.val : E → U) := by
  classical
  intro E R J K
  let u : E → U := Subtype.val
  have hS (x : E) : S x.val = A := x.property
  change J.comap u = K.comap u
  simp only [J, K, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  apply le_antisymm
  · refine sup_le le_sup_left (iSup_le fun j => ?_)
    by_cases hj : j ∈ A
    · have he : R j ∘ u = Sum.inr ∘ (L j ∘ u) := by
        funext x
        simp [R, u, hS x, hj]
      rw [he, ← MeasurableSpace.comap_comp]
      exact le_sup_of_le_right ((MeasurableSpace.comap_mono measurable_inr.comap_le).trans
        (le_iSup (fun i : A => MeasurableSpace.comap (L i.val ∘ u) inferInstance) ⟨j, hj⟩))
    · have he : R j ∘ u = fun _ => Sum.inl () := by
        funext x
        simp [R, u, hS x, hj]
      rw [he, MeasurableSpace.comap_const]
      exact bot_le
  · refine sup_le le_sup_left (iSup_le fun j => ?_)
    let read : Unit ⊕ ℝ → ℝ := Sum.elim (fun _ => 0) id
    have hr : Measurable read := measurable_const.sumElim measurable_id
    have he : L j.val ∘ u = read ∘ (R j.val ∘ u) := by
      funext x
      simp [R, read, u, hS x, j.property]
    rw [he, ← MeasurableSpace.comap_comp]
    exact le_sup_of_le_right ((MeasurableSpace.comap_mono hr.comap_le).trans
      (le_iSup (fun i : ℤ => MeasurableSpace.comap (R i ∘ u) inferInstance) j.val))

private theorem selected_condExp_on {U : Type*} [mU : MeasurableSpace U] {μ : Measure U}
    [IsFiniteMeasure μ] (I : MeasurableSpace U) (L : ℤ → U → ℝ)
    (S : U → Finset ℤ) (hS : Measurable[I] S) (hI : I ≤ mU)
    (hL : ∀ j, Measurable[mU] (L j)) (A : Finset ℤ) (f : U → ℝ) :
    let R := fun (j : ℤ) (x : U) =>
      if j ∈ S x then Sum.inr (L j x) else (Sum.inl () : Unit ⊕ ℝ)
    let J := I ⊔ ⨆ j : ℤ, MeasurableSpace.comap (R j) inferInstance
    let K := I ⊔ ⨆ j : A, MeasurableSpace.comap (L j.val) inferInstance
    μ[f | J] =ᵐ[μ.restrict (S ⁻¹' {A})] μ[f | K] := by
  intro R J K
  letI : MeasurableSpace U := mU
  have hJ : J ≤ mU := sup_le hI (iSup_le fun j => by
    have hS' : MeasurableSet[I] {x | j ∈ S x} :=
      @measurableSet_setOfPred U I _ |>.mpr ((@measurable_finset_iff ℤ U I _).mp hS j)
    exact ((measurable_inr.comp (hL j)).ite (hI _ hS') measurable_const).comap_le)
  have hK : K ≤ mU := sup_le hI (iSup_le fun j => (hL j.val).comap_le)
  have hE : MeasurableSet[I] (S ⁻¹' {A}) := hS (measurableSet_singleton _)
  have hEJ := (show I ≤ J from le_sup_left) _ hE
  have hEK := (show I ≤ K from le_sup_left) _ hE
  refine condExp_ae_eq_restrict_of_measurableSpace_eq_on hJ hK hEJ fun T => ?_
  rw [measurable_inter_iff_comap_subtype hEJ,
    measurable_inter_iff_comap_subtype hEK, selected_trace I L S A]

@[instance_reducible] private def fixedLetters {U : Type*} (I : MeasurableSpace U) (L : ℤ → U → ℝ) (A : Finset ℤ) :
    MeasurableSpace U := I ⊔ ⨆ j : A, MeasurableSpace.comap (L j.val) inferInstance

private theorem fixedLetters_prod {U V : Type*} [MeasurableSpace V]
    (I : MeasurableSpace U) (L : ℤ → U → ℝ) (A : Finset ℤ) :
    fixedLetters (I.prod inferInstance) (fun j (x : U × V) => L j x.1) A =
      (fixedLetters I L A).prod inferInstance := by
  simp only [fixedLetters, MeasurableSpace.prod, MeasurableSpace.comap_sup,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  ac_rfl

private theorem square_residual_integrable {U : Type*} [mU : MeasurableSpace U]
    {μ : Measure U} [IsFiniteMeasure μ] {J : MeasurableSpace U} {f : U → ℝ}
    (hf : Measurable[mU] f) (hb : ∀ x, |f x| ≤ 1) (hJ : J ≤ mU) :
    Integrable (fun x => (f x - μ[f | J] x) ^ 2) μ := by
  letI : MeasurableSpace U := mU
  have hg : Measurable (μ[f | J]) := stronglyMeasurable_condExp.measurable.mono hJ le_rfl
  refine bounded_integrable ((hf.sub hg).pow_const 2).aemeasurable (C := 4) ?_
  filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := J) (Eventually.of_forall hb)] with x hx
  have he := (abs_sub (f x) (μ[f | J] x)).trans (add_le_add (hb x) hx)
  rw [abs_pow]
  nlinarith [abs_nonneg (f x - μ[f | J] x)]

private theorem selected_residual_product {U V : Type*} [mU : MeasurableSpace U]
    [mV : MeasurableSpace V] {r : Measure U} {τ : Measure V}
    [IsProbabilityMeasure r] [IsProbabilityMeasure τ] (I : MeasurableSpace U) (hI : I ≤ mU)
    (L : ℤ → U → ℝ) (hL : ∀ j, Measurable[mU] (L j))
    (S : U × V → Finset ℤ) (hS : Measurable[I.prod mV] S)
    (f : U → ℝ) (hf : Measurable[mU] f) (hb : ∀ x, |f x| ≤ 1)
    (c : U → ℝ) (hc : Measurable[I] c) {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    let μ := @Measure.prod U V mU mV r τ
    let J := I.prod mV ⊔ ⨆ j : ℤ, MeasurableSpace.comap
      (fun p : U × V => if j ∈ S p then Sum.inr (L j p.1) else (Sum.inl () : Unit ⊕ ℝ)) inferInstance
    let g := fun p : U × V => (f p.1 - μ[(fun p : U × V => f p.1) | J] p)^2
    (∫ p, c p.1 * g p ∂μ) =
      ∫ p : U × V, c p.1 *
        r[(fun x => (f x - r[f | fixedLetters I L (S p)] x)^2) | I] p.1 ∂μ := by
  classical
  intro μ J g
  letI : MeasurableSpace U := mU
  let I' := I.prod mV
  letI : MeasurableSpace (U × V) := mU.prod mV
  have hI' : I' ≤ mU.prod mV := by
    change I.comap Prod.fst ⊔ mV.comap Prod.snd ≤ mU.comap Prod.fst ⊔ mV.comap Prod.snd
    exact sup_le_sup (MeasurableSpace.comap_mono hI) le_rfl
  have hJ : J ≤ mU.prod mV := sup_le hI' (iSup_le fun j => by
    have hSj := (@measurable_finset_iff ℤ (U × V) I' _).mp hS j
    have hSet := (@measurableSet_setOfPred (U × V) I' _).mpr hSj
    exact ((measurable_inr.comp ((hL j).comp measurable_fst)).ite
      (hI' _ hSet) measurable_const).comap_le)
  have hg : Integrable g μ := square_residual_integrable (hf.comp measurable_fst)
    (fun p => hb p.1) hJ
  have he (A : Finset ℤ) :
      ∀ᵐ p ∂μ, S p = A → μ[g | I'] p =
        r[(fun x => (f x - r[f | fixedLetters I L A] x)^2) | I] p.1 := by
    let E := S ⁻¹' {A}
    have hE : MeasurableSet[I'] E := hS (measurableSet_singleton _)
    let K := fixedLetters I L A
    letI : MeasurableSpace U := mU
    have hK : K ≤ mU := sup_le hI (iSup_le fun j => (hL j.val).comap_le)
    let gA := fun x => (f x - r[f | K] x)^2
    have hga : Integrable gA r := square_residual_integrable hf hb hK
    have hsel := selected_condExp_on (μ := μ) I' (fun j p => L j p.1) S hS hI'
      (fun j => (hL j).comp measurable_fst) A (fun p => f p.1)
    change μ[(fun p : U × V => f p.1) | J] =ᵐ[μ.restrict E]
      μ[(fun p : U × V => f p.1) | fixedLetters I' (fun j p => L j p.1) A] at hsel
    rw [fixedLetters_prod] at hsel
    have hprod : (fun p : U × V => r[f | K] p.1) =ᵐ[μ]
        μ[(fun p : U × V => f p.1) | K.prod mV] :=
      condExp_fst_product hK (bounded_integrable hf.aemeasurable (Eventually.of_forall hb))
    have hEq : g =ᵐ[μ.restrict E] fun p : U × V => gA p.1 := by
      filter_upwards [hsel.trans (ae_restrict_le hprod.symm)] with p hp
      change (f p.1 - μ[(fun p : U × V => f p.1) | J] p)^2 =
        (f p.1 - r[f | K] p.1)^2
      rw [hp]
    apply (ae_restrict_iff' (hI' E hE)).mp
    refine ((condExp_restrict_ae_eq_restrict hI' hE hg).symm.trans
      ((condExp_congr_ae hEq).trans
       ((condExp_restrict_ae_eq_restrict hI' hE
         ((measurePreserving_fst (μ := r) (ν := τ)).integrable_comp_of_integrable hga)).trans
        (ae_restrict_le (condExp_fst_product hI hga).symm))))
  have hpull := weighted_condExp_integral hI' (hc.comp (@measurable_fst U V I mV)) hg
    (fun p => hC p.1)
  refine hpull.symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr he] with p hp
  rw [hp _ rfl]
  rfl

private theorem weighted_variance_condExp {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : MeasurableSpace X} (hF : F ≤ mX)
    {v c : X → ℝ} (hv : Measurable[mX] v) (hb : ∀ x, |v x| ≤ 1)
    (hc : Measurable[F] c) {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    let p := μ[v | F]
    (∫ x, c x * (μ[(fun x => v x ^ 2) | F] x - p x ^ 2) ∂μ) =
      ∫ x, c x * (v x - p x) ^ 2 ∂μ := by
  intro p
  letI : MeasurableSpace X := mX
  have hp : Measurable[F] p := stronglyMeasurable_condExp.measurable
  have hpb : ∀ᵐ x ∂μ, |p x| ≤ 1 :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hb)
  have cv : Measurable c := hc.mono hF le_rfl
  have pv : Measurable p := hp.mono hF le_rfl
  have hV2 : Integrable (fun x => v x ^ 2) μ := by
    refine bounded_integrable (hv.pow_const 2).aemeasurable (C := 1) (Eventually.of_forall fun x => ?_)
    rw [abs_pow]
    nlinarith [hb x, abs_nonneg (v x)]
  have hcp : ∀ᵐ x ∂μ, |c x * p x| ≤ C := by
    filter_upwards [hpb] with x hx
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (by simpa using hC x)
  have hpp : Integrable (fun x => c x * p x ^ 2) μ := by
    refine bounded_integrable (cv.mul (pv.pow_const 2)).aemeasurable (C := C) ?_
    filter_upwards [hcp,hpb] with x h₁ h₂
    rw [pow_two, ← mul_assoc, abs_mul]
    exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans (by simpa using h₁)
  have hcpv : Integrable (fun x => (c x * p x) * v x) μ :=
    bounded_integrable ((cv.mul pv).mul hv).aemeasurable (C := C) (hcp.mono fun x hx => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)).trans (by simpa using hx))
  have hcv2 : Integrable (fun x => c x * (v x ^ 2)) μ :=
    hV2.bdd_mul cv.aestronglyMeasurable (Eventually.of_forall fun x => by simpa using hC x)
  have hcE : Integrable (fun x => c x * μ[(fun x => v x ^ 2) | F] x) μ :=
    integrable_condExp.bdd_mul cv.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hC x)
  have hpull := weighted_condExp_integral hF hc hV2 hC
  have horth : (∫ x, (c x * p x) * v x ∂μ) = ∫ x, c x * p x ^ 2 ∂μ := by
    have h := condExp_mul_of_stronglyMeasurable_left (hc.mul hp).stronglyMeasurable hcpv
      (bounded_integrable hv.aemeasurable (Eventually.of_forall hb))
    have hi := (integral_congr_ae h).symm.trans (integral_condExp hF)
    change (∫ x, (c x * p x) * p x ∂μ) = (∫ x, (c x * p x) * v x ∂μ) at hi
    simpa only [pow_two, mul_assoc] using hi.symm
  have hEq : (fun x => c x * (v x - p x)^2) =
      fun x => (c x * v x^2 - 2 * ((c x * p x) * v x)) + c x * p x^2 := by
    funext x
    ring
  simp_rw [mul_sub]
  rw [integral_sub hcE hpp, hpull, hEq]
  have hAdd := integral_add (hcv2.sub (hcpv.const_mul 2)) hpp
  change (∫ x, (c x * v x^2 - 2 * ((c x * p x) * v x)) + c x * p x^2 ∂μ) = _ at hAdd
  rw [hAdd]
  have hSub := integral_sub hcv2 (hcpv.const_mul 2)
  change (∫ x, ((fun x => c x * v x^2) - fun x => 2 * (c x * p x * v x)) x ∂μ) = _ at hSub
  rw [hSub, integral_const_mul, horth]
  ring

private theorem disintegration_residual {X U Z : Type*}
    [mX : MeasurableSpace X] [mU : MeasurableSpace U] [StandardBorelSpace U]
    [mZ : MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Z) [IsProbabilityMeasure ν] {F : MeasurableSpace X} (hF : F ≤ mX)
    (b : Z → X) (hb : @MeasurePreserving Z X mZ mX b ν μ)
    (W : X → U) (hW : Measurable[mX] W)
    (d : Z → U × U) (hd : Measurable d)
    (κ : @Kernel X U F mU) [IsMarkovKernel κ]
    (hκ : @ApDisintegration.Specs.Disintegrates X X U mX F mU μ id W κ)
    (hp : @ApDisintegration.Specs.Disintegrates Z X (U × U) mZ F (mU.prod mU) ν b d (κ ×ₖ κ))
    {v : U → ℝ} (hv : Measurable v) (hvB : ∀ z, |v z| ≤ 1)
    {c : X → ℝ} (hc : Measurable[F] c) {C : ℝ} (hcB : ∀ x, |c x| ≤ C) :
    (∫ p, c (b p) * gap (v (d p).1) (v (d p).2) ∂ν) =
      ∫ x, c x * ((v (W x) - μ[v ∘ W | F] x)^2) ∂μ := by
  letI : MeasurableSpace X := mX
  let μF := @Measure.map X X mX F id μ
  have hId : @MeasurePreserving X X mX F id μ μF :=
    @MeasurePreserving.mk X X mX F id μ μF (measurable_id'' hF) rfl
  have hbF : @MeasurePreserving Z X mZ F b ν μF :=
    @MeasurePreserving.comp Z X X mZ mX F ν μ μF id b hId hb
  let double : @Measure (X × U × U) (F.prod (mU.prod mU)) :=
    @Measure.compProd X (U × U) F (mU.prod mU) μF (κ ×ₖ κ)
  let cvar : X → ℝ := fun x =>
    c x * ((∫ z, v z ^ 2 ∂κ x) - (∫ z, v z ∂κ x)^2)
  have hcv : Measurable[F] cvar := by
    letI : MeasurableSpace X := F
    exact hc.mul ((hv.pow_const 2).stronglyMeasurable.integral_kernel.measurable.sub
      (hv.stronglyMeasurable.integral_kernel.measurable.pow_const 2))
  have hpush : @MeasurePreserving Z (X × U × U) mZ (F.prod (mU.prod mU))
      (fun z => (b z, d z)) ν double := by
    letI : MeasurableSpace X := F
    refine ⟨hbF.measurable.prodMk hd, ?_⟩
    unfold ApDisintegration.Specs.Disintegrates at hp
    exact hp.symm.trans (congrArg (fun m : @Measure X F => m ⊗ₘ (κ ×ₖ κ)) hbF.map_eq)
  have hm : ∀ᵐ x ∂μ, (∫ y, v y ∂κ x) = μ[v ∘ W | F] x := by
    have h := @ApDisintegration.conditionalTests X X U Unit ℝ mX F mU _ _ _ _ _ _ _ _
      μ _ id W κ _ (measurable_id'' hF) hW.aemeasurable hκ (fun _ => v)
      (fun _ => hv) (fun _ => ⟨1, fun z => by simpa using hvB z⟩)
    filter_upwards [h] with x hx
    have he := hx ()
    change _ = μ[_ | F.comap id] x at he
    rwa [MeasurableSpace.comap_id] at he
  have hm₂ : ∀ᵐ x ∂μ, (∫ y, v y ^ 2 ∂κ x) = μ[(fun x => v (W x) ^ 2) | F] x := by
    have h := @ApDisintegration.conditionalTests X X U Unit ℝ mX F mU _ _ _ _ _ _ _ _
      μ _ id W κ _ (measurable_id'' hF) hW.aemeasurable hκ (fun _ z => v z ^ 2)
      (fun _ => hv.pow_const 2) (fun _ => ⟨1, fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        nlinarith [hvB z, abs_nonneg (v z)]⟩)
    filter_upwards [h] with x hx
    have he := hx ()
    change _ = μ[_ | F.comap id] x at he
    rwa [MeasurableSpace.comap_id] at he
  calc
    _ = ∫ p : X × U × U, c p.1 * gap (v p.2.1) (v p.2.2) ∂double := by
      letI : MeasurableSpace X := F
      have ht : @Measurable _ ℝ (F.prod (mU.prod mU)) _ (fun p : X × U × U =>
          c p.1 * gap (v p.2.1) (v p.2.2)) :=
        (hc.comp measurable_fst).mul (((((hv.comp measurable_fst).comp measurable_snd).sub
          ((hv.comp measurable_snd).comp measurable_snd)).pow_const 2).div_const 2)
      have hm := hpush.map_eq
      have hA : AEStronglyMeasurable (fun p : X × U × U => c p.1 * gap (v p.2.1) (v p.2.2))
          (Measure.map (fun z => (b z, d z)) ν) := by
        rw [hm]
        exact ht.aestronglyMeasurable
      have hq := integral_map hpush.measurable.aemeasurable hA
      rw [hm] at hq
      exact hq.symm
    _ = ∫ x, cvar x ∂μF := by
      letI : MeasurableSpace X := F
      letI : IsProbabilityMeasure μF :=
        (@Measure.isProbabilityMeasure_map_iff X X mX F μ id
          (@Measurable.aemeasurable X X mX F id μ (measurable_id'' hF))).mpr inferInstance
      exact weighted_kernel_variance μF κ hv hvB hc hcB
    _ = ∫ x, cvar x ∂μ := by
      exact @integral_map X ℝ _ _ mX μ X F id
        (@Measurable.aemeasurable X X mX F id μ (measurable_id'' hF)) cvar
        (by letI : MeasurableSpace X := F; exact hcv.aestronglyMeasurable)
    _ = ∫ x, c x * (μ[(fun x => v (W x)^2) | F] x - μ[v ∘ W | F] x ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hm, hm₂] with x hx hy
      simp only [cvar, hx, hy]
    _ = _ := weighted_variance_condExp hF (hv.comp hW) (fun x => hvB (W x)) hc hcB

open private measurable_revealed prefixCompletion_apply from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem dilation_retains (P : PrefixModel Ω) (a : ℕ+) (H : ℝ) :
    let f := P.D a
    let I := P.toPrefixData.lowPrimeInformation H
    @Measurable Ω Ω I I f := by
  intro f I
  have he : @CodingTransportSpec.aeClosure Ω mΩ (@PrefixData.reference Ω mΩ
      (@PrefixModel.toPrefixData Ω mΩ P)) (I.comap f) = I :=
    (@CodingTransport.dilationInformation Ω mΩ P a H).2.1
  exact Measurable.of_comap_le
    ((@le_aeClosure Ω mΩ (@PrefixData.reference Ω mΩ
      (@PrefixModel.toPrefixData Ω mΩ P)) (I.comap f)).trans_eq he)

set_option backward.isDefEq.respectTransparency true in
private theorem selector_readable (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C) (s : ℝ)
    (hpool : CodingVersionsSpec.PoolReadable H C) :
    Measurable[copyInitial P H] (fun p : Ω × ℝ =>
      revealedIndices P H C w (P.D a p.1) p.2 s) := by
  let I := P.toPrefixData.lowPrimeInformation (H : ℝ)
  letI : MeasurableSpace Ω := mΩ
  let B := Marks H C × ℝ × ℝ
  let mB : MeasurableSpace B := inferInstance
  let f : Ω × B → Finset ℤ := fun p => revealedIndices P H C p.2.1 p.1 p.2.2.1 p.2.2.2
  have hf : @Measurable (Ω × B) (Finset ℤ) (I.prod mB) _ f := measurable_revealed P H C hpool
  let g : Ω × ℝ → Ω × B := fun p => (P.D a p.1, w, p.2, s)
  have hD : @Measurable Ω Ω I I (P.D a) := dilation_retains P a H
  have hg : @Measurable (Ω × ℝ) (Ω × B) (I.prod inferInstance) (I.prod mB) g :=
    (hD.comp (@measurable_fst Ω ℝ I _)).prodMk
      (measurable_const.prodMk ((@measurable_snd Ω ℝ I _).prodMk measurable_const))
  exact @Measurable.comp (Ω × ℝ) (Ω × B) (Finset ℤ)
    (I.prod inferInstance) (I.prod mB) _ f g hf hg

private theorem completed_prod_forget (P : PrefixModel Ω) :
    let r := completedPrefix P.toPrefixData unitCutoff
    let r₀ := P.M unitCutoff
    let m := P.toPrefixData.completedSpace
    @MeasurePreserving (Ω × ℝ) (Ω × ℝ) (m.prod inferInstance) (mΩ.prod inferInstance) id
      (@Measure.prod Ω ℝ m _ r offsetLaw) (@Measure.prod Ω ℝ mΩ _ r₀ offsetLaw) := by
  intro r r₀ m
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  have hm : mΩ ≤ m := le_eventuallyMeasurableSpace
  have hId : Measurable[m, mΩ] (id : Ω → Ω) := measurable_id'' hm
  have hr : @Measure.map Ω Ω m mΩ id r = P.M unitCutoff := by
    apply @Measure.ext Ω mΩ
    intro E hE
    rw [@Measure.map_apply Ω Ω m mΩ r id hId E hE]
    exact CodingSeed.completedPrefix_apply P.toPrefixData unitCutoff (hm E hE)
  have he := @Measure.map_prod_map Ω Ω ℝ m mΩ _ ℝ _ id id r offsetLaw _ hId measurable_id
  rw [hr, @Measure.map_id ℝ _ offsetLaw] at he
  exact @MeasurePreserving.mk _ _ (m.prod inferInstance) (mΩ.prod inferInstance) id _ _
    ((hId.comp (@measurable_fst Ω ℝ m _)).prodMk (@measurable_snd Ω ℝ m _)) he.symm

private theorem selected_risk_residual (O : Observable P) (H : ℕ) (C : ℝ) (a : ℕ+)
    (w : Marks H C) (s : ℝ) (i : ℕ) (hpool : CodingVersionsSpec.PoolReadable H C)
    (hsmooth : ∀ p : Nat.Primes, p.val ∣ a.val → (p.val : ℝ) ≤ H)
    (c : Ω → ℝ) (hc : Measurable[P.toPrefixData.lowPrimeInformation H] c)
    (hcBorel : Measurable[mΩ] c) {M : ℝ} (hM : ∀ x, |c x| ≤ M) :
    let r := completedPrefix P.toPrefixData unitCutoff
    let μ₀ := (P.M unitCutoff).prod offsetLaw
    let F := copyRevelation O H C a w s
    let f := fun p : Ω × ℝ => letter O (i : ℤ) p.1
    let risk' := fun p : Ω × ℝ => finiteRisk O H ((i : ℤ) * (a.val : ℤ))
      (revealedIndices P H C w (P.D a p.1) p.2 s) (P.D a p.1)
    let m := P.toPrefixData.completedSpace
    let μ := @Measure.prod Ω ℝ m _ r offsetLaw
    (∫ p, c p.1 * (f p - μ[f | F] p)^2 ∂μ) =
      ∫ p : Ω × ℝ, c p.1 * risk' p ∂μ₀ := by
  intro r μ₀ F f risk' m μ
  letI : MeasurableSpace Ω := mΩ
  let I := P.toPrefixData.lowPrimeInformation (H : ℝ)
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure r := CodingSeed.completedPrefix_probability P.toPrefixData unitCutoff
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  let S : Ω × ℝ → Finset ℤ := fun p => revealedIndices P H C w (P.D a p.1) p.2 s
  let L : ℤ → Ω → ℝ := fun j => letter O j ∘ P.D a
  let v := letter O (i : ℤ)
  have hI := CodingModel.information_le_completed P.toPrefixData H
  have hL (j : ℤ) : Measurable[m] (L j) := by
    have hD : Measurable[m, m] (P.D a) := by
      intro A hA
      exact @NullMeasurableSet.preimage Ω Ω mΩ mΩ P.toPrefixData.reference
        P.toPrefixData.reference (P.D a) A hA (CodingObservable.dilation_nonsingular P a)
    exact (CodingObservable.letter_properties O j).1.measurable'.comp hD
  have hv : Measurable[m] v := (CodingObservable.letter_properties O (i : ℤ)).1.measurable'
  have hb : ∀ x, |v x| ≤ 1 := (CodingObservable.letter_properties O (i : ℤ)).2.2
  let h := CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff
  have hr : r = CodingInvariantSpec.completedPrefix P.toPrefixData unitCutoff h := by
    apply @Measure.ext Ω m
    intro E hE
    exact (CodingSeed.completedPrefix_apply P.toPrefixData _ hE).trans
      (prefixCompletion_apply P unitCutoff E hE).symm
  let U : Ω × ℝ → ℝ := fun p => finiteRisk O H ((i : ℤ) * (a.val : ℤ)) (S p) (P.D a p.1)
  have hae : ∀ᵐ x ∂r, ∀ A : Finset ℤ,
      finiteRisk O H ((i : ℤ) * (a.val : ℤ)) A (P.D a x) = downstairsRisk O H a i A h x :=
    (ae_prefix_iff P.toPrefixData unitCutoff).mpr
      ((CodingRecenter.dilationRisk O H a i hsmooth h).mono fun x hx => hx.2)
  letI : MeasurableSpace (Ω × ℝ) := m.prod inferInstance
  calc
    _ = ∫ p : Ω × ℝ, c p.1 *
        r[(fun x => (v x - r[v | fixedLetters I L (S p)] x)^2) | I] p.1 ∂μ :=
      @selected_residual_product Ω ℝ m _ r offsetLaw _ _ I hI L hL S
        (selector_readable H C a w s hpool) v hv hb c hc M hM
    _ = ∫ p, c p.1 * U p ∂μ := by
      apply integral_congr_ae
      filter_upwards [(@Measure.quasiMeasurePreserving_fst Ω ℝ m _ r offsetLaw).ae hae] with p hp
      apply congrArg (fun y => c p.1 * y)
      change _ = finiteRisk O H ((i : ℤ) * (a.val : ℤ)) (S p) (P.D a p.1)
      rw [hp (S p)]
      unfold downstairsRisk
      rw [← hr]
      rfl
    _ = _ := by
      have hforget := completed_prod_forget P
      have hc' : Measurable[mΩ.prod inferInstance] (fun p : Ω × ℝ => c p.1) :=
        hcBorel.comp (@measurable_fst Ω ℝ mΩ _)
      have hA : @AEMeasurable _ ℝ _ (mΩ.prod inferInstance) (fun p => c p.1 * U p) μ₀ :=
        hc'.aemeasurable.mul (selected_aemeasurable (O := O) H C a w s _ hpool)
      have hmap := @MeasurePreserving.map_eq _ _ (m.prod inferInstance)
        (mΩ.prod inferInstance) id μ μ₀ hforget
      have hm := @MeasurePreserving.measurable _ _ (m.prod inferInstance)
        (mΩ.prod inferInstance) id μ μ₀ hforget
      have hA' := hA.aestronglyMeasurable
      have hi := @integral_map (Ω × ℝ) ℝ _ _ (m.prod inferInstance) μ (Ω × ℝ)
        (mΩ.prod inferInstance) id
        (@Measurable.aemeasurable _ _ (m.prod inferInstance) (mΩ.prod inferInstance) id μ hm)
        (fun p => c p.1 * U p) (hmap.symm ▸ hA')
      rw [hmap] at hi
      exact hi.symm

theorem copies : CopiesStatement := by
  intro Ω mΩ P O η seed H C a w s q hH hseed hpool hsmooth X mX μ F Q
  let m₀ := P.toPrefixData.completedSpace
  letI : MeasurableSpace Ω := mΩ
  let r := completedPrefix P.toPrefixData unitCutoff
  letI : IsProbabilityMeasure r := CodingSeed.completedPrefix_probability P.toPrefixData unitCutoff
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  letI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (@Measure.prod Ω ℝ m₀ _ r offsetLaw))
  obtain ⟨m, ν, hν, hb, hx, hκ, happrox, hent, hdec⟩ :=
    decodedCopies (O := O) seed H C a w s q hH hseed hpool hsmooth
  refine ⟨m, ν, hν, hb, hx, hκ, ?_, happrox, hent, hdec⟩
  intro i
  obtain ⟨κ, hMarkov, hsingle, hdouble⟩ := hκ
  let Z := X × Ω × Ω
  letI : MeasurableSpace Z := m
  letI : MeasurableSpace X := mX
  let b : Z → X := Prod.fst
  let x₁ : Z → Ω := fun p => p.2.1
  let x₂ : Z → Ω := fun p => p.2.2
  let x : X → Ω := Prod.fst
  let f := letter O (i.val : ℤ)
  have hfm : Measurable[m₀] f := (CodingObservable.letter_properties O (i.val : ℤ)).1.measurable'
  have hfB : ∀ x, |f x| ≤ 1 := (CodingObservable.letter_properties O (i.val : ℤ)).2.2
  obtain ⟨v₀, hv₀, he₀⟩ := CodingModel.borel_version P.toPrefixData
    (m := m₀) le_rfl (hfm.mono le_eventuallyMeasurableSpace le_rfl)
  let v := fun y => max (-1 : ℝ) (min 1 (v₀ y))
  have hv : Measurable[mΩ] v := measurable_const.max (measurable_const.min hv₀)
  have hvB (y : Ω) : |v y| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he : f =ᵐ[r] v :=
    ((ae_prefix_iff P.toPrefixData unitCutoff).mpr
      ((CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).ae_le he₀)).mono
      fun y hy => by
        have hB := abs_le.mp (hfB y)
        change f y = max (-1 : ℝ) (min 1 (v₀ y))
        rw [← hy, min_eq_right hB.2, max_eq_right hB.1]
  have hMarg : @MeasurePreserving X Ω mX m₀ x μ r :=
    @measurePreserving_fst Ω ℝ m₀ _ r offsetLaw _
  have hProj (z : Z → Ω) (hz : z ∈ ({x₁, x₂} : Set _)) :
      @MeasurePreserving Z Ω m m₀ z ν r :=
    @MeasurePreserving.comp Z X Ω m mX m₀ ν μ r x
      (fun p => (z p, (b p).2)) hMarg (hx z hz).1
  have hcopy (z : Z → Ω) (hz : z ∈ ({x₁, x₂} : Set _)) :
      (fun p => f (z p)) =ᵐ[ν] fun p => v (z p) :=
    (@MeasurePreserving.quasiMeasurePreserving Z Ω m m₀ ν r z (hProj z hz)).ae he
  have h1 := hcopy x₁ (Set.mem_insert _ _)
  have h2 := hcopy x₂ (Set.mem_insert_of_mem _ rfl)
  have hxe : f ∘ x =ᵐ[μ] v ∘ x :=
    (@MeasurePreserving.quasiMeasurePreserving X Ω mX m₀ μ r x hMarg).ae he
  let c := coefficient seed Q i.val
  have hQ : Measurable Q := measurable_test H C q
  have hQb (z : ProfiniteInt) : Q z ∈ Icc (0 : ℝ) 1 := (q _).property
  have hc := coefficient_readable seed hseed hpool q i.val
  have hc' := coeff_measurable seed hQ i.val
  have hcB := coeff_bound seed hQb i.val
  have hcF : Measurable[F] (c ∘ x) :=
    (hc.comp (@measurable_fst Ω ℝ (P.toPrefixData.lowPrimeInformation (H : ℝ)) _)).mono
      (show copyInitial P H ≤ F from le_sup_left) le_rfl
  have hW : @Measurable X Ω mX mΩ x :=
    (@measurable_fst Ω ℝ m₀ _).mono le_rfl le_eventuallyMeasurableSpace
  have hObs (z : Z → Ω) (hz : z ∈ ({x₁, x₂} : Set _)) :
      @Measurable Z Ω m mΩ z :=
    (@MeasurePreserving.measurable Z Ω m m₀ z ν r (hProj z hz)).mono le_rfl
      le_eventuallyMeasurableSpace
  have hd : @Measurable Z (Ω × Ω) m (mΩ.prod mΩ) Prod.snd :=
    (hObs x₁ (Set.mem_insert _ _)).prodMk (hObs x₂ (Set.mem_insert_of_mem _ rfl))
  have hpair := @disintegration_residual X Ω Z mX mΩ (CodingModel.standardBorel P.toPrefixData)
    m μ _ ν hν F (revelation_le H C a w s hpool) b hb x hW Prod.snd hd
    κ hMarkov hsingle hdouble v hv hvB (c ∘ x) hcF seed.M₀ (fun p => hcB p.1)
  calc
    _ = ∫ p : Z, c (b p).1 * gap (v (x₁ p)) (v (x₂ p)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [h1, h2] with p h₁ h₂
      change c (b p).1 * gap (f (x₁ p)) (f (x₂ p)) = _
      rw [h₁, h₂]
    _ = ∫ p : X, c p.1 * (v p.1 - μ[v ∘ x | F] p)^2 ∂μ := hpair
    _ = ∫ p : X, c p.1 * (f p.1 - μ[f ∘ x | F] p)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hxe, condExp_congr_ae (m := F) hxe] with p h₁ h₂
      change f p.1 = v p.1 at h₁
      rw [← h₁, ← h₂]
    _ = _ := selected_risk_residual O H C a w s i.val hpool hsmooth c hc hc' hcB

end
end OrdinaryV89.CodingRiskCopies
