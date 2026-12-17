import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialSeries
import Mathlib.NumberTheory.SumPrimeReciprocals
import Batteries.Tactic.OpenPrivate

open Filter Finset
open MeasureTheory hiding average
open scoped BigOperators Topology
open ShiftLimits.ValuationCostSpec (average)
open ShiftLimits.RotationTailData (divides)

namespace ComplexShiftLimits.RadialLimit

open ShiftSpec RadialLimitSpec ResidueSpec RadialSeriesSpec CentredLocalSpec

noncomputable section

open private small_summable large_rate_summable large_sum_eventually badPrimesThrough
  measurable_cutoffMask cutoffMask_eventually from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialSeries
open private continuousAt_centredPrimeSum weak_of_truncations fixed_reading_window translate_nat residue_prefix_unit
  remove_unit_observation measurable_centred_path from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private valuation_continuousAt probability_map_comp residue_marginal
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private memPrimesThrough primesThroughTendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
open private average_mono average_sum average_mul divides_bounds from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail

private def sparseCutoff (B : Set Nat.Primes) (a : RadialLogWeights B) (b : ℕ)
    (z : ProfiniteInt) : ℝ × ℝ :=
  (RadialSeriesSpec.cutoffMask B b z,
    ∑ p ∈ primesThrough b, largeRadialWeight B a p * (valuation p z : ℝ))

private def sparseModel (B : Set Nat.Primes) (a : RadialLogWeights B)
    (z : ProfiniteInt) : ℝ × ℝ :=
  (radialMask B z, largeRadialSeries B a z)

-- At nonpositive sites the centred statistic has value one. Use a sparse
-- pair whose mask and final normalized radius are both one there.
private def sparseInteger (B : Set Nat.Primes) (a : RadialLogWeights B)
    (bound : ℕ → ℕ) (m : ℤ) : ℝ × ℝ :=
  if 0 < m then sparseCutoff B a (bound m.toNat) (m.toNat : ProfiniteInt) else (1, -1)

private theorem sparseCutoff_measurable (B : Set Nat.Primes) (a : RadialLogWeights B) (b : ℕ) :
    Measurable (sparseCutoff B a b) :=
  (measurable_cutoffMask B b).prodMk (Finset.measurable_sum _ fun p _ =>
    measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (ComplexShiftLimits.measurableValuation p)))

private theorem cutoffMask_continuous (B : Set Nat.Primes) (b : ℕ) :
    Continuous (RadialSeriesSpec.cutoffMask B b) := by
  classical
  unfold RadialSeriesSpec.cutoffMask
  have he : {z : ProfiniteInt | ∀ p : B, p.val.val ≤ b → residue p.val.val z ≠ 0} =
      ⋂ p ∈ badPrimesThrough B b, {z : ProfiniteInt | residue p.val.val z = 0}ᶜ := by
    ext z
    simp [badPrimesThrough, memPrimesThrough]
  rw [he]
  exact (isClopen_biInter_finset fun p _ =>
    (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber p.val.val 0).compl).continuous_indicator
      continuous_const

private theorem sparseCutoff_continuousAt (B : Set Nat.Primes) (a : RadialLogWeights B) (b : ℕ)
    (z : ProfiniteInt) (hz : ∀ p : Nat.Primes, extendedValuation p z ≠ ⊤) :
    ContinuousAt (sparseCutoff B a b) z := by
  refine (cutoffMask_continuous B b).continuousAt.prodMk ?_
  let w := largeRadialWeight B a
  have he : (fun y : ProfiniteInt => ∑ p ∈ primesThrough b, w p * (valuation p y : ℝ)) =
      fun y => centredPrimeSum w b y + ∑ p ∈ primesThrough b, w p * valuationMean p := by
    funext y
    simp only [ResidueSpec.centredPrimeSum, mul_sub, Finset.sum_sub_distrib, sub_add_cancel]
  change ContinuousAt (fun y : ProfiniteInt => ∑ p ∈ primesThrough b, w p * (valuation p y : ℝ)) z
  rw [he]
  exact (continuousAt_centredPrimeSum w b z hz).add continuousAt_const

private theorem sparseModel_measurable (B : Set Nat.Primes) (a : RadialLogWeights B) :
    Measurable (sparseModel B a) :=
  (measurableRadialMask B).prodMk (measurableLargeRadialSeries B a)

private theorem sparseModel_in_measure {P : Type} [MeasurableSpace P]
    (μ : ProbabilityMeasure (P × ProfiniteInt))
    (hm : (μ : Measure (P × ProfiniteInt)).map Prod.snd = residueHaar)
    (B : Set Nat.Primes) (a : RadialLogWeights B) (ha : AdmissibleRadial B a) (H : Finset ℤ) :
    TendstoInMeasure (μ : Measure (P × ProfiniteInt))
      (fun b x (h : H) => sparseCutoff B a b (translate h x.2)) atTop
      (fun x (h : H) => sparseModel B a (translate h x.2)) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro b
    exact (Measurable.of_eval fun h : H => (sparseCutoff_measurable B a b).comp
      ((continuous_id.add continuous_const : Continuous (translate h)).measurable.comp
        measurable_snd)).aestronglyMeasurable
  have hall (h : H) : ∀ᵐ z ∂residueHaar, ∀ᶠ b in atTop,
      sparseCutoff B a b (translate h z) = sparseModel B a (translate h z) := by
    filter_upwards [large_sum_eventually ha h] with z hz
    filter_upwards [hz, cutoffMask_eventually B (translate h z)] with b hb hc
    exact Prod.ext hc hb
  have hall' (h : H) : ∀ᵐ x ∂(μ : Measure (P × ProfiniteInt)), ∀ᶠ b in atTop,
      sparseCutoff B a b (translate h x.2) = sparseModel B a (translate h x.2) := by
    have he : MeasurableSet {z | ∀ᶠ b in atTop,
        sparseCutoff B a b (translate h z) = sparseModel B a (translate h z)} := by
      simp only [eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
      apply MeasurableSet.iUnion
      intro b
      apply MeasurableSet.iInter
      intro j
      apply MeasurableSet.iInter
      intro _
      exact measurableSet_eq_fun ((sparseCutoff_measurable B a j).comp
        (continuous_id.add continuous_const : Continuous (translate h)).measurable)
        ((sparseModel_measurable B a).comp
          (continuous_id.add continuous_const : Continuous (translate h)).measurable)
    apply (ae_map_iff measurable_snd.aemeasurable he).mp
    rw [hm]
    exact hall h
  filter_upwards [ae_all_iff.mpr hall'] with x hx
  exact tendsto_pi_nhds.mpr fun h => tendsto_const_nhds.congr' ((hx h).mono fun _ h => h.symm)

private theorem residue_nat_zero (p : Nat.Primes) (n : ℕ) :
    residue p.val (n : ProfiniteInt) = 0 ↔ p.val ∣ n := by
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private def sparseHit (B : Set Nat.Primes) (a : RadialLogWeights B) (b : ℕ) (m : ℤ) : Prop :=
  0 < m ∧ ∃ p : Nat.Primes, b < p.val ∧ (p ∈ B ∨ largeRadialWeight B a p ≠ 0) ∧
    p.val ∣ m.toNat

private theorem sparseInteger_eq {B : Set Nat.Primes} {a : RadialLogWeights B} {b : ℕ}
    {m : ℤ} (hm : ¬ sparseHit B a b m) :
    sparseInteger B a id m = sparseInteger B a (fun _ => b) m := by
  classical
  by_cases hpos : 0 < m
  · simp only [sparseInteger, ite_eq_left hpos, id_eq, sparseCutoff]
    have hnot (p : Nat.Primes) (hp : b < p.val) (hs : p ∈ B ∨ largeRadialWeight B a p ≠ 0) :
        ¬ p.val ∣ m.toNat := fun hd => hm ⟨hpos, p, hp, hs, hd⟩
    apply Prod.ext
    · have he : (∀ p : B, p.val.val ≤ m.toNat → residue p.val.val (m.toNat : ProfiniteInt) ≠ 0) ↔
          ∀ p : B, p.val.val ≤ b → residue p.val.val (m.toNat : ProfiniteInt) ≠ 0 := by
        simp only [ne_eq, residue_nat_zero]
        constructor
        · intro h p _ hd
          exact h p (Nat.le_of_dvd (by omega) hd) hd
        · intro h p _ hd
          by_cases hp : p.val.val ≤ b
          · exact h p hp hd
          · exact hnot p.val (by omega) (Or.inl p.property) hd
      simp only [RadialSeriesSpec.cutoffMask, Set.indicator, Set.mem_ofPred_eq, he]
    · trans ∑ p ∈ primesThrough m.toNat ∩ primesThrough b,
          largeRadialWeight B a p * (valuation p (m.toNat : ProfiniteInt) : ℝ)
      · symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro p hp hp'
        have hpb : b < p.val := by
          by_contra h
          exact hp' (Finset.mem_inter.mpr ⟨hp, (memPrimesThrough p b).mpr (by omega)⟩)
        rw [show valuation p (m.toNat : ProfiniteInt) = _ from ResidueSampling.valuationNatCast p m.toNat]
        by_cases hw : largeRadialWeight B a p = 0
        · simp [hw]
        · have hz := hnot p hpb (Or.inr hw)
          simp [Nat.factorization_eq_zero_of_not_dvd hz]
      · apply Finset.sum_subset Finset.inter_subset_right
        intro p hp hp'
        rw [show valuation p (m.toNat : ProfiniteInt) = _ from ResidueSampling.valuationNatCast p m.toNat]
        have hz : ¬ p.val ∣ m.toNat := fun hd => hp' (Finset.mem_inter.mpr
          ⟨(memPrimesThrough p m.toNat).mpr (Nat.le_of_dvd (by omega) hd), hp⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hz]
  · simp [sparseInteger, hpos]

open Classical in
private def sparseRate (B : Set Nat.Primes) (a : RadialLogWeights B) (p : Nat.Primes) : ℝ :=
  if p ∈ B ∨ largeRadialWeight B a p ≠ 0 then 1 / (p.val : ℝ) else 0

private theorem sparseRate_nonneg (B : Set Nat.Primes) (a : RadialLogWeights B) (p : Nat.Primes) :
    0 ≤ sparseRate B a p := by
  unfold sparseRate
  split <;> positivity

private theorem sparseRate_summable {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) : Summable (sparseRate B a) := by
  classical
  have hB := (summable_subtype_iff_indicator (s := B) (f := fun p : Nat.Primes => 1 / (p.val : ℝ))).mp ha.1
  refine (hB.add (large_rate_summable ha)).of_nonneg_of_le (sparseRate_nonneg B a) fun p => ?_
  by_cases hp : p ∈ B <;> by_cases hl : largeRadialWeight B a p ≠ 0 <;>
    simp [sparseRate, hp, hl]

private def sparseTail (B : Set Nat.Primes) (a : RadialLogWeights B) (b : ℕ) : ℝ :=
  (∑' p, sparseRate B a p) - ∑ p ∈ primesThrough b, sparseRate B a p

private theorem sparseTail_tendsto {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) : Tendsto (sparseTail B a) atTop (𝓝 0) := by
  have ht : Tendsto (fun b => ∑ p ∈ primesThrough b, sparseRate B a p)
      atTop (𝓝 (∑' p, sparseRate B a p)) :=
    (sparseRate_summable ha).hasSum.comp primesThroughTendsto
  have hs := (tendsto_const_nhds (x := ∑' p, sparseRate B a p) (f := atTop)).sub ht
  rw [sub_self] at hs
  exact hs

private theorem hit_mass {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) (b : ℕ) (N : Positive) (h : ℤ) :
    (uniformPrefix N : Measure ℕ).real {n | sparseHit B a b ((n : ℤ) + h)} ≤
      sparseTail B a b + (h.natAbs : ℝ) / N.val := by
  classical
  let g (m : ℤ) : ℝ := if sparseHit B a b m then 1 else 0
  have hmass : (uniformPrefix N : Measure ℕ).real {n | sparseHit B a b ((n : ℤ) + h)} =
      average N.val (fun n => g ((n : ℤ) + h)) := by
    rw [DivisorVariance.average_eq_integral N]
    rw [← integral_indicator_one (μ := (uniformPrefix N : Measure ℕ))
      (Set.to_countable _).measurableSet]
    rfl
  rw [hmass]
  have hshift := (le_abs_self _).trans
    (ShiftLimits.ValuationCost.endpointMeanError N.val h g 1 N.property
      (fun m => by unfold g; split <;> norm_num)
      (fun m => by unfold g; split <;> norm_num))
  rw [one_mul] at hshift
  refine (sub_le_iff_le_add.mp hshift).trans ?_
  rw [add_comm (sparseTail B a b)]
  apply add_le_add_right
  let S := (primesThrough N.val) \ (primesThrough b)
  have hbound : average N.val (fun n => g n) ≤ ∑ p ∈ S, sparseRate B a p := by
    let w (p : Nat.Primes) : ℝ := if p ∈ B ∨ largeRadialWeight B a p ≠ 0 then 1 else 0
    have hw (p : Nat.Primes) : 0 ≤ w p := by unfold w; split <;> positivity
    refine (average_mono (g := fun n => ∑ p ∈ S, w p * divides p.val n) ?_).trans ?_
    · intro n hn
      by_cases hh : sparseHit B a b (n : ℤ)
      · have hh' := hh
        obtain ⟨_, p, hp, hg, hd⟩ := hh'
        rw [Int.toNat_natCast] at hd
        have hpN := (Nat.le_of_dvd (by have := (mem_Icc.mp hn).1; omega) hd).trans
          (mem_Icc.mp hn).2
        have hpS : p ∈ S := by simp [S, memPrimesThrough, hpN, hp.not_ge]
        have hl := Finset.single_le_sum (f := fun p : Nat.Primes => w p * divides p.val n)
          (fun q _ => mul_nonneg (hw q) (by unfold divides; split <;> positivity)) hpS
        simpa [g, hh, w, hg, divides, hd] using hl
      · simpa [g, hh] using Finset.sum_nonneg (s := S)
          (fun q _ => mul_nonneg (hw q) (show 0 ≤ divides q.val n by
            unfold divides; split <;> positivity))
    · rw [average_sum]
      apply Finset.sum_le_sum
      intro p _
      rw [average_mul]
      by_cases hp : p ∈ B ∨ largeRadialWeight B a p ≠ 0
      · simpa [w, sparseRate, hp] using (divides_bounds N.val p.val N.property p.property.pos).2
      · simp [w, sparseRate, hp]
  have hdis : Disjoint (primesThrough b) S := Finset.disjoint_left.mpr
    fun _ hp hpS => (Finset.mem_sdiff.mp hpS).2 hp
  have hsum := (sparseRate_summable ha).sum_le_tsum (primesThrough b ∪ S)
    (fun p _ => sparseRate_nonneg B a p)
  rw [Finset.sum_union hdis] at hsum
  exact hbound.trans (by unfold sparseTail; linarith)

private theorem sparse_window_small {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (H : Finset ℤ)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b in atTop, ∀ᶠ j in atTop, (uniformPrefix (N j) : Measure ℕ).real
      {n : ℕ | ε < dist (fun h : H => sparseInteger B a id ((n : ℤ) + h))
        (fun h : H => sparseInteger B a (fun _ => b) ((n : ℤ) + h))} < δ := by
  let κ := δ / (2 * (H.card + 1 : ℝ))
  have hκ : 0 < κ := by unfold κ; positivity
  filter_upwards [(sparseTail_tendsto ha).eventually_lt_const hκ] with b hb
  have hend (h : H) : Tendsto (fun j => (h.val.natAbs : ℝ) / (N j).val) atTop (𝓝 0) := by
    have hi : Tendsto (fun j => ((N j).val : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    simpa [div_eq_mul_inv] using hi.const_mul (h.val.natAbs : ℝ)
  filter_upwards [eventually_all.mpr fun h : H => (hend h).eventually_lt_const hκ] with j hj
  let U (h : H) : Set ℕ := {n | sparseHit B a b ((n : ℤ) + h)}
  have hsub : {n : ℕ | ε < dist (fun h : H => sparseInteger B a id ((n : ℤ) + h))
        (fun h : H => sparseInteger B a (fun _ => b) ((n : ℤ) + h))} ⊆ ⋃ h : H, U h := by
    intro n hn
    by_contra he
    have heq : (fun h : H => sparseInteger B a id ((n : ℤ) + h)) =
        (fun h : H => sparseInteger B a (fun _ => b) ((n : ℤ) + h)) := by
      funext h
      exact sparseInteger_eq (fun hh => he (Set.mem_iUnion.mpr ⟨h, hh⟩))
    change ε < dist _ _ at hn
    rw [heq, dist_self] at hn
    exact hε.not_gt hn
  refine (measureReal_mono hsub).trans_lt ((measureReal_iUnion_fintype_le U).trans_lt ?_)
  calc
    _ ≤ ∑ _h : H, (κ + κ) := Finset.sum_le_sum fun h _ =>
      (hit_mass ha b (N j) h).trans (add_le_add hb.le (hj h).le)
    _ < δ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (↑H.attach.card : ℝ) * (κ + κ) < δ
      rw [Finset.card_attach]
      dsimp [κ]
      rw [← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

private theorem sparse_adjoin {P : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P]
    (N : ℕ → Positive) (X : ℕ → ℕ → P) (μ : ProbabilityMeasure (P × ProfiniteInt))
    (B : Set Nat.Primes) (a : RadialLogWeights B) (ha : AdmissibleRadial B a)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hX : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => (X j n, (n : ProfiniteInt)))) atTop (𝓝 μ)) :
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n =>
      ((X j n, (n : ProfiniteInt)), fun h : ℤ => sparseInteger B a id ((n : ℤ) + h))))
      atTop (𝓝 (μ.map fun x => (x, fun h : ℤ => sparseModel B a (translate h x.2)))) := by
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  have hp : Continuous (fun x : (P × ProfiniteInt) × Path (ℝ × ℝ) =>
      (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)) :=
    continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
  simp_rw [probability_map_comp _ (measurable_of_countable _) hp.measurable]
  have hm : Measurable (fun x : P × ProfiniteInt =>
      (x, fun h : ℤ => sparseModel B a (translate h x.2))) :=
    measurable_id.prodMk (Measurable.of_eval fun h => (sparseModel_measurable B a).comp
      ((continuous_id.add continuous_const : Continuous (translate h)).measurable.comp
        measurable_snd))
  rw [probability_map_comp _ hm hp.measurable]
  refine weak_of_truncations _ μ _ _ _ (fun b _ n (h : H) =>
      sparseInteger B a (fun _ => b) ((n : ℤ) + h)) _ ?_ (fun b => ?_) (fun b => ?_)
    (sparseModel_in_measure μ (residue_marginal N X μ hN hX) B a ha H)
    (sparse_window_small ha N hN H)
  · exact Measurable.of_eval fun h : H => (sparseModel_measurable B a).comp
      ((continuous_id.add continuous_const : Continuous (translate h)).measurable.comp
        measurable_snd)
  · exact Measurable.of_eval fun h : H => (sparseCutoff_measurable B a b).comp
      ((continuous_id.add continuous_const : Continuous (translate h)).measurable.comp
        measurable_snd)
  · refine fixed_reading_window N X μ hN hX H (sparseCutoff B a b)
      (sparseInteger B a (fun _ => b)) (sparseCutoff_measurable B a b)
      (sparseCutoff_continuousAt B a b) ?_
    intro n h hh
    simp [sparseInteger, hh, translate_nat n h hh]

private theorem radial_product {f : Positive → ℝ} {B : Set Nat.Primes} {a : RadialLogWeights B}
    (hf : IsCompletelyMultiplicative f) (hp : HasRadialData f B a)
    (ha : AdmissibleRadial B a) (m : Positive) :
    f m = ∏ p ∈ primesThrough m.val, f ⟨p.val, p.property.pos⟩ ^ m.val.factorization p.val := by
  classical
  have hgood : ∃ p : Nat.Primes, p ∉ B := by
    by_contra he
    push Not at he
    have hB : B = Set.univ := Set.eq_univ_of_forall he
    have hs := (summable_subtype_iff_indicator (s := B) (f := fun p : Nat.Primes => 1 / (p.val : ℝ))).mp ha.1
    exact Nat.Primes.not_summable_one_div (by simpa [hB] using hs)
  obtain ⟨q, hq⟩ := hgood
  have hq' : f ⟨q.val, q.property.pos⟩ ≠ 0 := by rw [hp, dite_eq_right hq]; exact Real.exp_ne_zero _
  have hone : f 1 = 1 := by
    let Q : ℕ+ := ⟨q.val, q.property.pos⟩
    have h : f ((1 : ℕ+) * Q) = f 1 * f Q := hf 1 Q
    rw [one_mul] at h
    exact mul_right_cancel₀ hq' (by simpa only [one_mul] using h.symm)
  let F : ℕ+ →* ℝ := { toFun := f, map_one' := hone, map_mul' := hf }
  let S := primesThrough m.val
  let g (p : Nat.Primes) : ℕ+ := ⟨p.val, p.property.pos⟩
  have hmul : (∏ p ∈ S, g p ^ m.val.factorization p.val) = m := by
    apply Subtype.ext
    change ((∏ p ∈ S, g p ^ m.val.factorization p.val : ℕ+) : ℕ) = m.val
    rw [PNat.coe_prod]
    simp only [show ∀ (x : ℕ+) (n : ℕ), ((x ^ n : ℕ+) : ℕ) = (x : ℕ) ^ n from
      fun x n => map_pow PNat.coeMonoidHom x n]
    change (∏ p ∈ S, p.val ^ m.val.factorization p.val) = m.val
    refine (Nat.prod_factorization_pow_eq_self m.ne_zero).symm.trans ?_ |>.symm
    change (∏ p ∈ m.val.factorization.support, p ^ m.val.factorization p) = _
    let T := S.filter fun p => p.val ∈ m.val.factorization.support
    calc
      _ = ∏ p ∈ T, p.val ^ m.val.factorization p.val := by
        apply Finset.prod_bij (fun p hp => (⟨p, Nat.prime_of_mem_primeFactors hp⟩ : Nat.Primes))
        · intro p hp
          exact Finset.mem_filter.mpr ⟨(memPrimesThrough _ _).mpr
            (Nat.le_of_dvd m.property (Nat.dvd_of_mem_primeFactors hp)), hp⟩
        · intro p _ q _ e
          exact congrArg Subtype.val e
        · intro p hp
          exact ⟨p.val, (Finset.mem_filter.mp hp).2, rfl⟩
        · intros
          rfl
      _ = _ := Finset.prod_subset (Finset.filter_subset _ _) fun p _ hp => by
        have hz : m.val.factorization p.val = 0 := Finsupp.notMem_support_iff.mp
          (fun h => hp (Finset.mem_filter.mpr ⟨‹p ∈ S›, h⟩))
        simp [hz]
  change F m = ∏ p ∈ S, F (g p) ^ m.val.factorization p.val
  simp_rw [← map_pow]
  rw [← map_prod, hmul]

private theorem radial_weight_sum {B : Set Nat.Primes} (a : RadialLogWeights B)
    {p : Nat.Primes} (hp : p ∉ B) :
    smallRadialWeight B a p + largeRadialWeight B a p = a ⟨p, hp⟩ := by
  by_cases hs : |a ⟨p, hp⟩| ≤ 1
  · simp [RadialSpec.smallRadialWeight, RadialSpec.largeRadialWeight, hp, hs, not_lt.mpr hs]
  · simp [RadialSpec.smallRadialWeight, RadialSpec.largeRadialWeight, hp, hs, lt_of_not_ge hs]

private theorem normalized_eq {f : Positive → ℝ} {B : Set Nat.Primes} {a : RadialLogWeights B}
    (hf : IsCompletelyMultiplicative f) (hp : HasRadialData f B a)
    (ha : AdmissibleRadial B a) (N : Positive) (m : ℤ) :
    normalizedObservation f B a N m =
      ((sparseInteger B a id m).1, (sparseInteger B a id m).1 *
        Real.exp (integerCentred (smallRadialWeight B a) N.val m + (sparseInteger B a id m).2)) := by
  classical
  by_cases hm : 0 < m
  · let k : Positive := ⟨m.toNat, by omega⟩
    let S := primesThrough k.val
    let v (p : Nat.Primes) := k.val.factorization p.val
    let w₁ := smallRadialWeight B a
    let w₂ := largeRadialWeight B a
    have hvalue := radial_product hf hp ha k
    have hlogs : (∑ p ∈ S, w₁ p * (v p : ℝ)) + (∑ p ∈ S, w₂ p * (v p : ℝ)) =
        ∑ p ∈ S, (w₁ p + w₂ p) * (v p : ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib]
    have hl : (∑ p ∈ S, w₂ p * (valuation p (k.val : ProfiniteInt) : ℝ)) =
        ∑ p ∈ S, w₂ p * (v p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p _
      exact congrArg (fun t : ℕ => w₂ p * (t : ℝ)) (ResidueSampling.valuationNatCast p k.val)
    let C : ℝ := radialCentre B a N.val
    let U : Set ProfiniteInt := {z | ∀ p : B, p.val.val ≤ k.val → residue p.val.val z ≠ 0}
    change (extend _ m) = _
    simp only [ShiftSpec.extend, integerCentred, sparseInteger, dite_eq_left hm,
      ite_eq_left hm, id_eq, sparseCutoff]
    change ((if f k = 0 then 0 else 1), Real.exp (-C) * f k) =
      ((U.indicator fun _ => (1 : ℝ)) (k.val : ProfiniteInt),
        (U.indicator fun _ => (1 : ℝ)) (k.val : ProfiniteInt) *
          Real.exp ((∑ p ∈ S, w₁ p * (v p : ℝ)) - C +
            ∑ p ∈ S, w₂ p * (valuation p (k.val : ProfiniteInt) : ℝ)))
    rw [hl]
    by_cases hU : (k.val : ProfiniteInt) ∈ U
    · have hprod : f k = Real.exp ((∑ p ∈ S, w₁ p * (v p : ℝ)) +
          ∑ p ∈ S, w₂ p * (v p : ℝ)) := by
        rw [hvalue, hlogs, Real.exp_sum]
        apply Finset.prod_congr rfl
        intro p hpS
        by_cases hb : p ∈ B
        · have hd : ¬ p.val ∣ k.val := fun hd =>
            hU ⟨p, hb⟩ ((memPrimesThrough p k.val).mp hpS) ((residue_nat_zero p k.val).2 hd)
          simp [v, Nat.factorization_eq_zero_of_not_dvd hd]
        · rw [hp, dite_eq_right hb, show w₁ p + w₂ p = a ⟨p, hb⟩ from radial_weight_sum a hb,
            mul_comm, Real.exp_nat_mul]
      rw [hprod, Set.indicator_of_mem hU]
      simp only [Real.exp_ne_zero, ite_false, one_mul, ← Real.exp_add]
      congr 2
      ring
    · have hz : f k = 0 := by
        change ¬ ∀ p : B, p.val.val ≤ k.val → residue p.val.val (k.val : ProfiniteInt) ≠ 0 at hU
        push Not at hU
        obtain ⟨p, hle, hd⟩ := hU
        rw [hvalue]
        apply Finset.prod_eq_zero ((memPrimesThrough p.val k.val).mpr hle)
        rw [hp, dite_eq_left p.property, zero_pow
          (p.val.property.factorization_pos_of_dvd k.ne_zero ((residue_nat_zero p.val k.val).1 hd)).ne']
      simp [Set.indicator_of_notMem hU, hz]
  · simp [normalizedObservation, ShiftSpec.extend, sparseInteger, integerCentred, hm]
    rfl

private theorem observation_measurable (B : Set Nat.Primes) (a : RadialLogWeights B) :
    Measurable (radialObservation B a) :=
  Measurable.of_eval fun h =>
    ((measurableRadialMask B).prodMk (measurableRadialRadius B a)).comp
      (continuous_id.add continuous_const : Continuous (translate h)).measurable

theorem adjoinRadial : adjoinRadialStatement := by
  intro P _ _ _ _ N X μ f B a hf hp ha hN hX
  let E := Path (ℝ × ℝ)
  let G (y : P × ProfiniteInt) : (P × E) × ProfiniteInt :=
    ((y.1, fun h => sparseModel B a (translate h y.2)), y.2)
  let X' (j n : ℕ) : P × E :=
    (X j n, fun h => sparseInteger B a id ((n : ℤ) + h))
  let swap (x : (P × ProfiniteInt) × E) : (P × E) × ProfiniteInt := ((x.1.1, x.2), x.1.2)
  have hs : Continuous swap :=
    (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hm : Measurable (fun y : P × ProfiniteInt =>
      (y, fun h : ℤ => sparseModel B a (translate h y.2))) :=
    measurable_id.prodMk (Measurable.of_eval fun h => (sparseModel_measurable B a).comp
      ((continuous_id.add continuous_const : Continuous (translate h)).measurable.comp measurable_snd))
  have hG : Measurable G := hs.measurable.comp hm
  have hX' : Tendsto (fun j => (uniformPrefix (N j)).map (fun n => (X' j n, (n : ProfiniteInt))))
      atTop (𝓝 (μ.map G)) := by
    have hs' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (sparse_adjoin N X μ B a ha hN hX) hs
    simp_rw [probability_map_comp _ (measurable_of_countable _) hs.measurable] at hs'
    rw [probability_map_comp _ hm hs.measurable] at hs'
    exact hs'
  have hc := CentredLocal.adjoinCentred N X' (μ.map G)
    (smallRadialWeight B a) (small_summable ha) hN hX'
  let F (x : ((P × E) × ProfiniteInt) × Path ℝ) : (P × ProfiniteInt) × E :=
    ((x.1.1.1, x.1.2), fun h =>
      ((x.1.1.2 h).1, (x.1.1.2 h).1 * Real.exp (x.2 h + (x.1.1.2 h).2)))
  have hF : Continuous F := by
    refine (continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk
      (continuous_pi fun h => ?_)
    have h₁ := (continuous_apply h).comp (continuous_fst.fst.snd :
      Continuous (fun x : ((P × E) × ProfiniteInt) × Path ℝ => x.1.1.2))
    have h₂ := (continuous_apply h).comp (continuous_snd :
      Continuous (fun x : ((P × E) × ProfiniteInt) × Path ℝ => x.2))
    exact h₁.fst.prodMk (h₁.fst.mul (Real.continuous_exp.comp (h₂.add h₁.snd)))
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hc hF
  simp_rw [probability_map_comp _ (measurable_of_countable _) hF.measurable] at hh
  have hcmap : Measurable (fun y : (P × E) × ProfiniteInt =>
      (y, centredSeriesPath (smallRadialWeight B a) y.2)) :=
    measurable_id.prodMk ((measurable_centred_path _).comp measurable_snd)
  rw [probability_map_comp _ hcmap hF.measurable,
    probability_map_comp _ hG (hF.measurable.comp hcmap)] at hh
  change Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
    ((X j n, (n : ProfiniteInt)), fun h : ℤ => normalizedObservation f B a (N j) ((n : ℤ) + h))))
    atTop (𝓝 (μ.map fun y => (y, radialObservation B a y.2)))
  simp_rw [normalized_eq hf hp ha]
  exact hh

theorem identifyRadialLimit : identifyRadialLimitStatement := by
  intro P _ _ _ _ N X ν f B a hf hp ha hN h
  have hbase := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (continuous_fst : Continuous (Prod.fst :
      (P × ProfiniteInt) × Path (ℝ × ℝ) → P × ProfiniteInt))
  simp_rw [probability_map_comp _ (measurable_of_countable _) measurable_fst] at hbase
  exact tendsto_nhds_unique h (adjoinRadial N X (ν.map Prod.fst) f B a hf hp ha hN hbase)

/-- The paper's complex-valued functions supply radial data through the norm. -/
theorem normRadialData (f : Positive → ℂ) (hf : IsCompletelyMultiplicative f) :
    let B : Set Nat.Primes := {p | f ⟨p.val, p.property.pos⟩ = 0}
    let a : RadialLogWeights B := fun p => Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖
    IsCompletelyMultiplicative (fun n => ‖f n‖) ∧ HasRadialData (fun n => ‖f n‖) B a := by
  classical
  dsimp only
  refine ⟨?_, ?_⟩
  · intro m n
    change ‖f (m * n)‖ = ‖f m‖ * ‖f n‖
    rw [hf m n, norm_mul]
  · intro p
    change ‖f ⟨p.val, p.property.pos⟩‖ =
      if f ⟨p.val, p.property.pos⟩ = 0 then 0 else Real.exp (Real.log ‖f ⟨p.val, p.property.pos⟩‖)
    by_cases hp : f ⟨p.val, p.property.pos⟩ = 0
    · simp [hp]
    · rw [ite_eq_right hp, Real.exp_log (norm_pos_iff.mpr hp)]

theorem radialLimit : radialLimitStatement := by
  intro f B a hf hp ha
  let N (j : ℕ) : Positive := Nat.succPNat j
  have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have h := remove_unit_observation N _ (radialObservation B a) (observation_measurable B a)
    (adjoinRadial N (fun _ _ => ()) _ f B a hf hp ha hN (residue_prefix_unit N hN))
  have hcofinal : Tendsto (fun n : ℕ+ => n.natPred) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun m n h => Nat.sub_le_sub_right h 1) ?_
    intro b
    exact ⟨Nat.succPNat b, by simp⟩
  exact (h.comp hcofinal).congr' (.of_forall fun n => by
    simp only [Function.comp_apply, N, PNat.succPNat_natPred])

theorem unmaskedRadialLimit : unmaskedRadialLimitStatement := by
  intro f a hf hp ha
  let G (y : ProfiniteInt × Path (ℝ × ℝ)) : ProfiniteInt × Path ℝ :=
    (y.1, fun h => (y.2 h).2)
  have hG : Continuous G :=
    continuous_fst.prodMk (continuous_pi fun h => ((continuous_apply h).comp continuous_snd).snd)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (radialLimit f ∅ a hf hp ha) hG
  simp_rw [probability_map_comp _ (measurable_of_countable _) hG.measurable] at h
  let ν : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  have hmap : Measurable (fun z : ProfiniteInt => (z, radialObservation ∅ a z)) :=
    measurable_id.prodMk (observation_measurable ∅ a)
  change Tendsto _ atTop (𝓝 ((ν.map fun z => (z, radialObservation ∅ a z)).map G)) at h
  rw [probability_map_comp ν hmap hG.measurable] at h
  have he (N : Positive) (i : ℤ) : (normalizedObservation f ∅ a N i).2 =
      extend (fun m => Real.exp (-radialCentre ∅ a N.val) * f m) i := by
    by_cases hi : 0 < i <;> simp [normalizedObservation, ShiftSpec.extend, hi]
  change Tendsto (fun N : Positive => (uniformPrefix N).map (fun n : ℕ =>
      ((n : ProfiniteInt), fun h : ℤ => (normalizedObservation f ∅ a N ((n : ℤ) + h)).2)))
      atTop (𝓝 ((ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ :
        ProbabilityMeasure ProfiniteInt)) (fun z => (z, fun h =>
          radialRadius ∅ a (translate h z))))) at h
  simp_rw [he] at h
  have hr (z : ProfiniteInt) : radialRadius ∅ a z = unmaskedRadius ∅ a z := by
    simp [RadialSpec.radialRadius, RadialSpec.radialMask, RadialSpec.radialLiveSet]
  simp_rw [hr] at h
  exact h

end
end ComplexShiftLimits.RadialLimit
