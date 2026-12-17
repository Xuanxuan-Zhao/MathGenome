import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalSeries
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ResidueBackground

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace ComplexShiftLimits.LocalSeries

open LocalSeriesSpec

noncomputable section

private theorem translatePreserving (h : ℤ) :
    MeasurePreserving (translate h) residueHaar residueHaar := by
  change MeasurePreserving (fun z => z + diagonal h) residueHaar residueHaar
  simpa only [add_comm (diagonal h)] using ResidueHaar.translationInvariant (diagonal h)

private theorem termMemLp (a : Nat.Primes → ℝ) (h : ℤ) (p : Nat.Primes) :
    MemLp (centredTerm a h p) 2 residueHaar :=
  ((ResidueBasics.valuationMoments p h).1.sub (memLp_const _)).const_mul _

private theorem termMean (a : Nat.Primes → ℝ) (h : ℤ) (p : Nat.Primes) :
    (∫ z, centredTerm a h p z ∂residueHaar) = 0 := by
  let V : ProfiniteInt → ℝ := fun z => valuation p (translate h z)
  have hv := ResidueBasics.valuationMoments p h
  change (∫ z, a p * (V z - valuationMean p) ∂residueHaar) = 0
  rw [integral_const_mul, integral_sub (hv.1.integrable one_le_two) (integrable_const _),
    hv.2.1, integral_const]
  simp

private theorem termVariance (a : Nat.Primes → ℝ) (h : ℤ) (p : Nat.Primes) :
    variance (centredTerm a h p) residueHaar = varianceWeight a p := by
  let V : ProfiniteInt → ℝ := fun z => valuation p (translate h z)
  have hv := ResidueBasics.valuationMoments p h
  change variance (fun z => a p * (V z - valuationMean p)) residueHaar = _
  rw [variance_const_mul]
  simp only [sub_eq_add_neg]
  rw [variance_add_const (X := V) hv.1.aestronglyMeasurable, hv.2.2]

theorem centredBlockVariance : centredBlockVarianceStatement := by
  intro a h s
  have hm := fun p => termMemLp a h p
  have hind : iIndepFun (centredTerm a h) residueHaar := by
    apply (ResidueBasics.valuationsIndependent h).comp
      (fun p (n : ℕ) => a p * ((n : ℝ) - valuationMean p))
    intro p
    fun_prop
  refine ⟨(by convert memLp_finsetSum s (fun p _ => hm p) using 1; ext z; simp), ?_, ?_⟩
  · simp only [Finset.sum_apply]
    rw [integral_finsetSum s (fun p _ => (hm p).integrable one_le_two)]
    simp [termMean]
  · rw [IndepFun.variance_sum (fun p _ => hm p) (fun i _ j _ hij => hind.indepFun hij)]
    simp only [termVariance]

private abbrev BlockLp := Lp ℝ 2 residueHaar

private def block (a : Nat.Primes → ℝ) (h : ℤ) (s : Finset Nat.Primes) : BlockLp :=
  (centredBlockVariance a h s).1.toLp (∑ p ∈ s, centredTerm a h p)

private theorem blockCoe (a : Nat.Primes → ℝ) (h : ℤ) (s : Finset Nat.Primes) :
    ⇑(block a h s) =ᵐ[residueHaar] ∑ p ∈ s, centredTerm a h p :=
  MemLp.coeFn_toLp _

private theorem normSq (f : BlockLp) :
    ‖f‖ ^ 2 = ∫ z, (f z) ^ 2 ∂residueHaar := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp [pow_two]

private theorem blockNormSq (a : Nat.Primes → ℝ) (h : ℤ) (s : Finset Nat.Primes) :
    ‖block a h s‖ ^ 2 = ∑ p ∈ s, varianceWeight a p := by
  have H := centredBlockVariance a h s
  rw [normSq, ← H.2.2, variance_eq_integral H.1.aemeasurable, H.2.1]
  apply integral_congr_ae
  filter_upwards [blockCoe a h s] with z hz
  simp [hz]

private theorem blockSub (a : Nat.Primes → ℝ) (h : ℤ) {s t : Finset Nat.Primes}
    (hst : s ⊆ t) : block a h t - block a h s = block a h (t \ s) := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (block a h t) (block a h s), blockCoe a h t,
    blockCoe a h s, blockCoe a h (t \ s)] with z hsub ht hs hd
  rw [hsub, Pi.sub_apply, ht, hs, hd]
  simpa only [Finset.sum_apply] using
    (sub_eq_iff_eq_add.mpr (Finset.sum_sdiff hst (f := fun p => centredTerm a h p z)).symm)

private theorem varianceSummable {a : Nat.Primes → ℝ} (ha : SquareSummablePrimeWeights a) :
    Summable (varianceWeight a) := by
  apply Summable.of_nonneg_of_le (fun p => by positivity) _ (ha.mul_left 4)
  intro p
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hp0 : (0 : ℝ) < p.val := by linarith
  have hb : 0 < (p.val : ℝ) - 1 := by linarith
  calc
    _ ≤ a p ^ 2 * (4 / (p.val : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (div_le_div_iff₀ (sq_pos_of_pos hb) hp0).2
      nlinarith [sq_nonneg ((p.val : ℝ) - 2)]
    _ = _ := by ring

@[simp] private theorem memPrimesThrough (p : Nat.Primes) (N : ℕ) :
    p ∈ primesThrough N ↔ p.val ≤ N := by
  unfold Nat.Primes at p
  change p ∈ (Finset.range (N + 1)).subtype Nat.Prime ↔ p.val ≤ N
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

private theorem primesThroughMono : Monotone primesThrough :=
  fun m n h p hp => (memPrimesThrough p n).2 (((memPrimesThrough p m).1 hp).trans h)

private theorem primesThroughTendsto : Tendsto primesThrough atTop atTop :=
  primesThroughMono.tendsto_atTop_finset fun p => ⟨p.val, by simp⟩

private theorem blockPrimeCoe (a : Nat.Primes → ℝ) (h : ℤ) (N : ℕ) :
    ⇑(block a h (primesThrough N)) =ᵐ[residueHaar]
      (fun z => centredPrimeSum a N (translate h z)) := by
  filter_upwards [blockCoe a h (primesThrough N)] with z hz
  simpa only [Finset.sum_apply, ResidueSpec.centredPrimeSum] using hz

private theorem blockCauchy {a : Nat.Primes → ℝ} (ha : SquareSummablePrimeWeights a)
    (h : ℤ) : CauchySeq (fun N => block a h (primesThrough N)) := by
  classical
  have hS := (varianceSummable ha).hasSum.comp primesThroughTendsto
  have hC := (Metric.cauchySeq_iff'.mp hS.cauchySeq)
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hC (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun M hM => ?_⟩
  have hsub := primesThroughMono hM
  rw [dist_eq_norm, blockSub a h hsub]
  have hlt := hN M hM
  rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, ← Finset.sum_sdiff hsub (f := varianceWeight a),
    add_sub_cancel_right, abs_of_nonneg (Finset.sum_nonneg fun p _ => by positivity)] at hlt
  have heq := blockNormSq a h (primesThrough M \ primesThrough N)
  nlinarith [norm_nonneg (block a h (primesThrough M \ primesThrough N))]

private theorem memPrimeSum (a : Nat.Primes → ℝ) (h : ℤ) (N : ℕ) :
    MemLp (fun z => centredPrimeSum a N (translate h z)) 2 residueHaar :=
  (Lp.memLp _).ae_eq (blockPrimeCoe a h N)

private theorem centredSeriesUnshifted {a : Nat.Primes → ℝ} (ha : SquareSummablePrimeWeights a) :
    MemLp (centredSeries a) 2 residueHaar ∧
      Tendsto (fun N => eLpNorm (fun z => centredPrimeSum a N z - centredSeries a z)
        2 residueHaar) atTop (𝓝 0) := by
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete (blockCauchy ha 0)
  have hmeas := (Lp.memLp F).aestronglyMeasurable
  let f := hmeas.mk F
  have hf : (F : ProfiniteInt → ℝ) =ᵐ[residueHaar] f := hmeas.ae_eq_mk
  have h0 (N : ℕ) : ⇑(block a 0 (primesThrough N)) =ᵐ[residueHaar] centredPrimeSum a N := by
    simpa [ResidueSpec.translate, ResidueSpec.diagonal] using blockPrimeCoe a 0 N
  have hprob : TendstoInMeasure residueHaar (centredPrimeSum a) atTop f :=
    (tendstoInMeasure_of_tendsto_Lp hF).congr_left h0 |>.congr_right hf
  have hcanonical := centredSeriesLimit a ⟨f, hmeas.stronglyMeasurable_mk.measurable, hprob⟩
  have heq := hf.trans (tendstoInMeasure_ae_unique hprob hcanonical)
  refine ⟨(Lp.memLp F).ae_eq heq, ?_⟩
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hF).congr'
  exact Eventually.of_forall fun N => eLpNorm_congr_ae ((h0 N).sub heq)

theorem centredSeriesL2 : centredSeriesL2Statement := by
  intro a ha h
  have hm := translatePreserving h
  have ⟨hm0, ht⟩ := centredSeriesUnshifted ha
  refine ⟨(measurableCentredSeries a).comp hm.measurable, hm0.comp_measurePreserving hm, ?_⟩
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  exact (eLpNorm_comp_measurePreserving
    (((measurableCentredPrimeSum a N).sub (measurableCentredSeries a)).aestronglyMeasurable)
    hm (p := 2)).symm

theorem centredSeriesTail : centredSeriesTailStatement := by
  classical
  intro a ha h N
  have ⟨_, hmf, ht⟩ := centredSeriesL2 a ha h
  let F := hmf.toLp (fun z => centredSeries a (translate h z))
  let B := fun M => block a h (primesThrough M)
  have hB : Tendsto B atTop (𝓝 F) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' B F).2
    refine ht.congr' (Eventually.of_forall fun M => ?_)
    exact eLpNorm_congr_ae ((blockPrimeCoe a h M).sub (MemLp.coeFn_toLp hmf)).symm
  let one : BlockLp := indicatorConstLp 2 MeasurableSet.univ (by simp) (1 : ℝ)
  have innerIntegral (G : BlockLp) : inner ℝ one G = ∫ z, G z ∂residueHaar := by
    simpa only [one, Measure.restrict_univ] using
      L2.inner_indicatorConstLp_one MeasurableSet.univ (by simp) G
  have blockMean (M : ℕ) : (∫ z, B M z ∂residueHaar) = 0 :=
    (integral_congr_ae (blockCoe a h (primesThrough M))).trans
      (centredBlockVariance a h (primesThrough M)).2.1
  have hmean : (∫ z, F z ∂residueHaar) = 0 := by
    have hc := (tendsto_const_nhds (x := one)).inner hB (𝕜 := ℝ)
    simp only [innerIntegral, blockMean] at hc
    exact (tendsto_nhds_unique tendsto_const_nhds hc).symm
  have hf : (∫ z, centredSeries a (translate h z) ∂residueHaar) = 0 :=
    (integral_congr_ae (MemLp.coeFn_toLp hmf)).symm.trans hmean
  have hb : (∫ z, centredPrimeSum a N (translate h z) ∂residueHaar) = 0 :=
    (integral_congr_ae (blockPrimeCoe a h N)).symm.trans (blockMean N)
  have hz : (∫ z, centredSeries a (translate h z) - centredPrimeSum a N (translate h z)
      ∂residueHaar) = 0 := by
    rw [integral_sub (hmf.integrable one_le_two) ((memPrimeSum a h N).integrable one_le_two),
      hf, hb, sub_zero]
  refine ⟨hz, ?_⟩
  have htail : MemLp (fun z => centredSeries a (translate h z) -
      centredPrimeSum a N (translate h z)) 2 residueHaar := hmf.sub (memPrimeSum a h N)
  rw [variance_eq_integral htail.aemeasurable, hz]
  simp only [sub_zero]
  have hlim := ((hB.sub tendsto_const_nhds : Tendsto (fun M => B M - B N) atTop
    (𝓝 (F - B N))).norm.pow 2)
  have hw := varianceSummable ha
  have hW := (hw.hasSum.comp primesThroughTendsto).sub
    (tendsto_const_nhds (x := ∑ p ∈ primesThrough N, varianceWeight a p))
  have hW' : Tendsto (fun M => ‖B M - B N‖ ^ 2) atTop
      (𝓝 ((∑' p, varianceWeight a p) - ∑ p ∈ primesThrough N, varianceWeight a p)) := by
    refine hW.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have hsub := primesThroughMono hM
    rw [blockSub a h hsub, blockNormSq, Function.comp_apply, ← Finset.sum_sdiff hsub (f := varianceWeight a),
      add_sub_cancel_right]
  have he := tendsto_nhds_unique hlim hW'
  rw [← hw.sum_add_tsum_subtype_compl (primesThrough N), add_sub_cancel_left] at he
  calc
    _ = ‖F - B N‖ ^ 2 := by
      rw [normSq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub F (B N), MemLp.coeFn_toLp hmf, blockPrimeCoe a h N]
        with z hz hf hb
      change F z = _ at hf
      change B N z = _ at hb
      rw [hz, Pi.sub_apply, hf, hb]
    _ = _ := by
      rw [he]
      let e : {p : Nat.Primes // p ∉ primesThrough N} ≃ {p : Nat.Primes // N < p.val} :=
        Equiv.subtypeEquivRight (fun p => by simp)
      exact e.tsum_eq (fun p => varianceWeight a p.val)

theorem localFactorVersions : localFactorVersionsStatement := by
  intro χ w hw
  refine ⟨measurableLocalFactorPath χ w, fun h => ?_⟩
  let a := principalAngle w
  let c := fun z => localCharacter χ (translate h z)
  have hc : Measurable c := (measurableLocalCharacter χ).comp (translatePreserving h).measurable
  have ht := (centredSeriesL2 a hw h).2.2
  have hp := tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) ht
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun N => ?_)).2
  · intro ns hns
    obtain ⟨ms, hms, hf⟩ := (hp.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hf] with z hz
    exact tendsto_const_nhds.mul ((Circle.exp.continuous.tendsto _).comp hz)
  · exact (hc.mul (Circle.exp.continuous.measurable.comp
      ((measurableCentredPrimeSum a N).comp (translatePreserving h).measurable))).aestronglyMeasurable

private theorem conductorPartPos (χ : ModelCharacter) (z : ProfiniteInt) :
    0 < conductorPart χ z := by
  exact Finset.prod_pos fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _

private theorem conductorPartFactorization (χ : ModelCharacter) (z : ProfiniteInt)
    (r : Nat.Primes) :
    (conductorPart χ z).factorization r.val =
      if r.val ∈ (χ.level : ℕ).primeFactors then valuation r z else 0 := by
  classical
  change (∏ p : (χ.level : ℕ).primeFactors,
    p.val ^ valuation (OrdinaryV89.ProfiniteInt.primeIndex p) z).factorization r.val = _
  rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors p.property).ne_zero)]
  calc
    _ = ∑ p : (χ.level : ℕ).primeFactors, if p.val = r.val then valuation r z else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors p.property).factorization]
      by_cases hp : p.val = r.val
      · have he : OrdinaryV89.ProfiniteInt.primeIndex p = r := Subtype.ext hp
        simp [hp, he]
      · simp [hp, Ne.symm hp]
    _ = _ := by
      by_cases hr : r.val ∈ (χ.level : ℕ).primeFactors
      · rw [ite_eq_left hr, Finset.sum_eq_single (⟨r.val, hr⟩ : (χ.level : ℕ).primeFactors)]
        · simp
        · intro p _ hp
          exact ite_eq_right fun he => hp (Subtype.ext he)
        · simp
      · rw [ite_eq_right hr]
        apply Finset.sum_eq_zero
        intro p _
        apply ite_eq_right
        intro he
        exact hr (he ▸ p.property)

private theorem conductorQuotientValuation (χ : ModelCharacter) (z : ProfiniteInt)
    (r : Nat.Primes) (hz : z r ≠ 0) :
    let m := conductorPart χ z
    ((z r : ℚ_[r.val]) / (m : ℚ_[r.val])).valuation =
      (valuation r z : ℤ) - ((conductorPart χ z).factorization r.val : ℤ) := by
  dsimp only
  have hm : (conductorPart χ z : ℚ_[r.val]) ≠ 0 := by
    exact_mod_cast (conductorPartPos χ z).ne'
  rw [div_eq_mul_inv, Padic.valuation_mul (PadicInt.coe_ne_zero.2 hz) (inv_ne_zero hm),
    Padic.valuation_inv, Padic.valuation_natCast, ← Nat.factorization_def _ r.property]
  exact congrArg (fun x : ℤ => x + -((conductorPart χ z).factorization r.val : ℤ))
    (PadicInt.valuation_coe (z r))

private theorem stripConductorMul (χ : ModelCharacter) (z : ProfiniteInt) :
    (conductorPart χ z : ProfiniteInt) * stripConductor χ z = z := by
  funext r
  let m := conductorPart χ z
  let x : ℚ_[r.val] := (z r : ℚ_[r.val]) / (m : ℚ_[r.val])
  have hm : (m : ℚ_[r.val]) ≠ 0 := by exact_mod_cast (conductorPartPos χ z).ne'
  have hx : ‖x‖ ≤ 1 := by
    by_cases hz : z r = 0
    · simp [x, hz]
    · rw [Padic.norm_le_one_iff_val_nonneg]
      change 0 ≤ ((z r : ℚ_[r.val]) / (m : ℚ_[r.val])).valuation
      rw [conductorQuotientValuation χ z r hz, conductorPartFactorization]
      split <;> simp
  change (m : OrdinaryV89.PrimeIntegers r) * divideLocal r m (z r) = z r
  change (m : OrdinaryV89.PrimeIntegers r) *
    (if hx' : ‖x‖ ≤ 1 then Padic.lift x hx' else 0) = z r
  rw [dite_eq_left hx, ← PadicInt.coe_inj, PadicInt.coe_mul, PadicInt.coe_natCast]
  change (m : ℚ_[r.val]) * x = _
  dsimp only [x]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hm]

theorem stripConductorUnit : stripConductorUnitStatement := by
  classical
  intro χ z hz
  let q : ℕ := χ.level
  let _ : NeZero q := ⟨χ.level.ne_zero⟩
  refine ⟨stripConductorMul χ z, ?_⟩
  let y := stripConductor χ z
  change IsUnit (residue q y)
  rw [← ZMod.natCast_zmod_val (residue q y), ZMod.isUnit_iff_coprime]
  by_contra hn
  obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hpMem := Nat.mem_primeFactors.mpr ⟨hp, hpq, χ.level.ne_zero⟩
  let r : Nat.Primes := ⟨p, hp⟩
  let _ : Fact r.val.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hr : z r ≠ 0 := hz ⟨p, hpMem⟩
  have hv := conductorQuotientValuation χ z r hr
  rw [conductorPartFactorization, ite_eq_left hpMem, sub_self] at hv
  let x : ℚ_[r.val] := (z r : ℚ_[r.val]) / (conductorPart χ z : ℚ_[r.val])
  have hx : ‖x‖ ≤ 1 := (Padic.norm_le_one_iff_val_nonneg x).2 hv.ge
  have hyr : y r = Padic.lift x hx := by
    change (if hx' : ‖x‖ ≤ 1 then Padic.lift x hx' else 0) = _
    rw [dite_eq_left hx]
  have hy0 : y r ≠ 0 := by
    rw [hyr, ← PadicInt.coe_ne_zero]
    exact div_ne_zero (PadicInt.coe_ne_zero.2 hr) (by exact_mod_cast (conductorPartPos χ z).ne')
  have hv0 : valuation r y = 0 := by
    change (y r).valuation = 0
    exact_mod_cast (PadicInt.valuation_coe (y r)).symm.trans
      (show (y r : ℚ_[r.val]).valuation = 0 by rw [hyr]; exact hv)
  let _ : NeZero (r.val ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpq' : r.val ^ 1 ∣ q := by change p ^ 1 ∣ q; simpa using hpq
  have hres : residue (r.val ^ 1) y = 0 := by
    rw [← OrdinaryV89.ProfiniteInt.residue_compatible (r.val ^ 1) q hpq' y,
      ← ZMod.natCast_zmod_val (residue q y), map_natCast, ZMod.natCast_eq_zero_iff]
    change p ^ 1 ∣ (residue q y).val
    simpa using hpn
  have hle := (leExtendedValuationIffResidueZero r y 1).2 hres
  rw [extendedValuationOfNonzero r y hy0] at hle
  change (1 : WithTop ℤ) ≤ ((valuation r y : ℤ) : WithTop ℤ) at hle
  rw [hv0] at hle
  exact (by decide : ¬ (1 : WithTop ℤ) ≤ ((0 : ℕ) : ℤ)) hle

theorem stripConductorAE : stripConductorAEStatement := by
  intro χ
  filter_upwards [ResidueBasics.valuationsFinite] with z hz h
  apply stripConductorUnit
  intro p hp
  exact hz (OrdinaryV89.ProfiniteInt.primeIndex p) h (extendedValuationAtZero _ _ hp)

private theorem valuationDiagonal (n : ℕ) (r : Nat.Primes) :
    valuation r (diagonal (n : ℤ)) = n.factorization r.val := by
  rw [Nat.factorization_def _ r.property]
  have he := PadicInt.valuation_coe (diagonal (n : ℤ) r)
  change (n : ℚ_[r.val]).valuation = (valuation r (diagonal (n : ℤ)) : ℤ) at he
  rw [Padic.valuation_natCast] at he
  exact_mod_cast he.symm

set_option backward.isDefEq.respectTransparency false in
theorem localCharacterDiagonal : localCharacterDiagonalStatement := by
  intro χ n hn
  let z := diagonal (n : ℤ)
  let m := ShiftLimits.ResidueBackgroundSpec.conductorPart χ n
  have hm : conductorPart χ z = m := by
    change (∏ p : (χ.level : ℕ).primeFactors,
      p.val ^ valuation (OrdinaryV89.ProfiniteInt.primeIndex p) z) = _
    unfold m ShiftLimits.ResidueBackgroundSpec.conductorPart
    calc
      _ = ∏ p : (χ.level : ℕ).primeFactors, p.val ^ n.factorization p.val := by
        apply Finset.prod_congr rfl
        intro p _
        rw [valuationDiagonal]
        rfl
      _ = _ := Finset.prod_coe_sort (χ.level : ℕ).primeFactors (fun p => p ^ n.factorization p)
  have hd : m ∣ n := by
    rw [← hm, ← Nat.factorization_le_iff_dvd (conductorPartPos χ z).ne' hn.ne']
    intro p
    by_cases hp : p.Prime
    · change (conductorPart χ z).factorization (⟨p, hp⟩ : Nat.Primes).val ≤ n.factorization p
      rw [conductorPartFactorization]
      split
      · exact (valuationDiagonal n ⟨p, hp⟩).le
      · exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have hmn : m * (n / m) = n := Nat.mul_div_cancel' hd
  have hstrip : stripConductor χ z = (n / m : ℕ) := by
    funext p
    change divideLocal p (conductorPart χ z) (z p) = ((n / m : ℕ) : OrdinaryV89.PrimeIntegers p)
    rw [hm]
    have hy : z p = ((n / m : ℕ) : OrdinaryV89.PrimeIntegers p) * (m : OrdinaryV89.PrimeIntegers p) := by
      change (n : OrdinaryV89.PrimeIntegers p) = _
      rw [← Nat.cast_mul, mul_comm, hmn]
    rw [hy]
    exact divideLocalOfMul p (hm ▸ (conductorPartPos χ z).ne') _
  let _ : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  have hχ := ShiftLimits.ResidueBackground.characterStrip χ n hn
  have hu : IsUnit (residue (χ.level : ℕ) (stripConductor χ z)) := by
    rw [hstrip, map_natCast, ZMod.isUnit_iff_coprime]
    exact hχ.1
  apply Subtype.ext
  change ((ResidueSpec.localCharacter χ z : Circle) : ℂ) = _
  unfold ResidueSpec.localCharacter
  dsimp only
  rw [dite_eq_left hu]
  change χ.character (residue (χ.level : ℕ) (stripConductor χ z)) = _
  rw [hstrip, map_natCast]
  exact hχ.2.symm

end
end ComplexShiftLimits.LocalSeries
