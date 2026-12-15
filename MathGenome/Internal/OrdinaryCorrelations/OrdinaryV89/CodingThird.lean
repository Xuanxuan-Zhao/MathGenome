import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingThird
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBackground
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilySampling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTests
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingLastWeight
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology BigOperators ENNReal

namespace OrdinaryV89.CodingThird

open CodingBackgroundSpec CodingCodeSpec CodingFamilySamplingSpec CodingLastWeightSpec
open CodingModelSpec CodingObservableSpec CodingPropagationSpec CodingRowsSpec
open CodingTableSpec CodingTestsSpec CodingThirdSpec
open CodingAveragedWeightsSpec (weight)

noncomputable section

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
variable {κ : ℝ} {N : ℕ+}

open private samplePhase_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBackground
open private weight_measurable weight_nonneg_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame

theorem thirdCoupling_conditional : thirdCouplingStatement.{u} := by
  intro Ω mΩ P κ hκ N O a T ν hν v
  obtain ⟨m, hm, hforward, hback, b, hb, hdiag, hpair⟩ := hν
  letI := mΩ
  let μ := longMeasure (P := P) a T
  let α := samplePhase P.toPrefixData ⟨v.val, v.property.pos⟩
  let m' := m ⊔ MeasurableSpace.comap α inferInstance
  letI := mΩ
  have hm' : m' ≤ mΩ := sup_le hm
    (samplePhase_measurable P.toPrefixData ⟨v.val, v.property.pos⟩).comap_le
  letI : StandardBorelSpace Ω := CodingModel.standardBorel P.toPrefixData
  letI : IsProbabilityMeasure μ := P.probability _
  refine ⟨_, m, hm, hforward, hback, b, hb, hdiag, hpair, hm',
    condExpKernel μ m', inferInstance, compProd_trim_condExpKernel hm', rfl⟩

private theorem kernel_marginal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (b : @Kernel Ω Ω m mΩ) [IsMarkovKernel b]
    (hb : (μ.trim hm) ⊗ₘ b =
      @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ) :
    b ∘ₘ μ.trim hm = μ := by
  rw [← Measure.snd_compProd, hb]
  exact (@Measure.snd_map_prodMk Ω Ω Ω mΩ m mΩ id id μ
    (measurable_id'' hm) measurable_id).trans Measure.map_id

private theorem pair_marginals {μ : Measure Ω} [IsProbabilityMeasure μ]
    {info : MeasurableSpace Ω} {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)}
    (hν : @ConditionalPair Ω mΩ μ info ν) :
    @MeasurePreserving _ _ (mΩ.prod mΩ) mΩ Prod.fst ν μ ∧
      @MeasurePreserving _ _ (mΩ.prod mΩ) mΩ Prod.snd ν μ := by
  obtain ⟨m, hm, _, _, b, hb, hd, rfl⟩ := hν
  letI := mΩ
  have h := kernel_marginal hm b hd
  constructor
  · refine ⟨measurable_fst, ?_⟩
    rw [← Measure.fst, Measure.snd_compProd]
    ext s hs
    rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) (b ×ₖ b).aemeasurable]
    calc
      _ = (b ∘ₘ μ.trim hm) s := by
        rw [Measure.bind_apply hs b.aemeasurable]
        apply lintegral_congr
        intro x
        change (b ×ₖ b) x {p | p.1 ∈ s} = _
        simpa only [Kernel.fst_prod] using (Kernel.fst_apply' (b ×ₖ b) x hs).symm
      _ = μ s := congrArg (fun μ : @Measure Ω mΩ => μ s) h
  · refine ⟨measurable_snd, ?_⟩
    rw [← Measure.snd, Measure.snd_compProd]
    ext s hs
    rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs) (b ×ₖ b).aemeasurable]
    calc
      _ = (b ∘ₘ μ.trim hm) s := by
        rw [Measure.bind_apply hs b.aemeasurable]
        apply lintegral_congr
        intro x
        simpa only [Kernel.snd_prod] using (Kernel.snd_apply' (b ×ₖ b) x hs).symm
      _ = μ s := congrArg (fun μ : @Measure Ω mΩ => μ s) h

private theorem rowGap_nonneg (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (hW : ∀ z, 0 ≤ W z) (x : Ω × Ω) :
    0 ≤ rowGap L O p s W x := by
  unfold rowGap rowAverage
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (CodingCode.weight_nonneg L _) (hW _)) (abs_nonneg _))

private def primeHit (q : Nat.Primes) (z : ProfiniteInt) : ℝ := by
  classical
  exact if ProfiniteInt.Divides q.val z then (q.val : ℝ) else 0

private theorem primeHit_nonneg (q : Nat.Primes) (z : ProfiniteInt) : 0 ≤ primeHit q z := by
  unfold primeHit
  split <;> positivity

private theorem rowGap_expansion (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (x : Ω × Ω) :
    rowGap L O p s W x =
      (1 / (N.val * p.val : ℝ)) * ∑ i : Fin (N.val * p.val),
        (divisibilityWeight ℝ s.val (P.z x.1) i.val *
          (blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) *
            delta O (N.val * p.val) x i)) * W (P.z x.1 + (i.val : ProfiniteInt)) := by
  classical
  letI : NeZero s.val := ⟨s.property.ne'⟩
  simp only [rowGap, rowAverage, rowIndices, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold divisibilityWeight
  split <;> simp_all <;> ring

private theorem row_exchange (L : Block P N) (O : Observable P) (p : ℕ+)
    (F G : Finset Nat.Primes) (x : Ω × Ω) :
    (∑ v : G, (G.card : ℝ)⁻¹ *
      rowGap L O p ⟨v.val.val, v.val.property.pos⟩ (weight F) x) =
    (∑ v : F, (F.card : ℝ)⁻¹ *
      rowGap L O p ⟨v.val.val, v.val.property.pos⟩ (weight G) x) := by
  classical
  have expand (H : Finset Nat.Primes) (z : ProfiniteInt) :
      weight H z = ∑ q : H, (H.card : ℝ)⁻¹ * primeHit q.val z := by
    unfold weight primeHit
    rw [Finset.mul_sum]
    exact (Finset.sum_attach H (fun q => (H.card : ℝ)⁻¹ *
      if ProfiniteInt.Divides q.val z then (q.val : ℝ) else 0)).symm
  simp_rw [rowGap_expansion, expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  unfold divisibilityWeight primeHit
  simp only [PNat.mk_coe]
  ring

private theorem row_dilate_le (L : Block P N) (O : Observable P) (p d s : ℕ+)
    (W : ProfiniteInt → ℝ) (hW : ∀ z, 0 ≤ W z) (x : Ω × Ω) :
    rowGap L O p (d * s) W x ≤ (d.val : ℝ) * rowGap L O p s W x := by
  classical
  simp only [rowGap_expansion, mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  letI : NeZero (d.val * s.val) := ⟨Nat.mul_ne_zero d.property.ne' s.property.ne'⟩
  letI : NeZero s.val := ⟨s.property.ne'⟩
  let z := P.z x.1 + (i.val : ProfiniteInt)
  have hhit : ProfiniteInt.Divides (d.val * s.val) z → ProfiniteInt.Divides s.val z := by
    intro h
    unfold ProfiniteInt.Divides at *
    rw [← ProfiniteInt.residue_compatible s.val (d.val * s.val) (dvd_mul_left _ _) z, h,
      map_zero]
  have hnon : 0 ≤ blockWeight L z * delta O (N.val * p.val) x i :=
    mul_nonneg (CodingCode.weight_nonneg L _) (abs_nonneg _)
  have hd : 0 ≤ (d.val : ℝ) := Nat.cast_nonneg _
  by_cases h : ProfiniteInt.Divides (d.val * s.val) z
  · simp only [divisibilityWeight, PNat.mul_coe, show ProfiniteInt.Divides
      (d.val * s.val) (P.z x.1 + (i.val : ProfiniteInt)) from h, ite_true,
      show ProfiniteInt.Divides s.val (P.z x.1 + (i.val : ProfiniteInt)) from hhit h,
      Nat.cast_mul]
    exact le_of_eq (by ring)
  · simp only [divisibilityWeight, PNat.mul_coe, show ¬ProfiniteInt.Divides
      (d.val * s.val) (P.z x.1 + (i.val : ProfiniteInt)) from h, ite_false, zero_mul]
    have hs0 : 0 ≤ (if ProfiniteInt.Divides s.val z then (s.val : ℝ) else 0) := by
      split <;> positivity
    rw [mul_zero]
    exact mul_nonneg hd (mul_nonneg (one_div_nonneg.mpr (by positivity))
      (mul_nonneg hs0 (mul_nonneg (CodingCode.weight_nonneg L _)
        (mul_nonneg (abs_nonneg _) (hW z)))))

private theorem rowGap_integrable (L : Block P N) (O : Observable P) (a : Table κ N.val)
    {ν : Measure (Ω × Ω)}
    (h₁ : MeasurePreserving Prod.fst ν (longMeasure (P := P) a L.T))
    (h₂ : MeasurePreserving Prod.snd ν (longMeasure (P := P) a L.T))
    (s : ℕ+) (W : ProfiniteInt → ℝ) (hW : Measurable W)
    (C : ℝ) (hC : ∀ z, |W z| ≤ C) :
    Integrable (rowGap L O (rowScale a) s W) ν := by
  classical
  letI : IsProbabilityMeasure (longMeasure (P := P) a L.T) := P.probability _
  letI : IsProbabilityMeasure ν := ⟨calc
    ν Set.univ = (ν.map Prod.fst) Set.univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
    _ = 1 := by rw [h₁.map_eq]; exact measure_univ⟩
  letI : NeZero s.val := ⟨s.property.ne'⟩
  eta_expand
  simp only [rowGap_expansion]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  let z := fun x : Ω × Ω => P.z x.1 + (i.val : ProfiniteInt)
  have hz : Measurable z := (P.measurable_z.comp measurable_fst).add_const _
  have hz0 : MeasurableSet {x | ProfiniteInt.Divides s.val (z x)} :=
    ((ProfiniteInt.continuous_residue s.val).measurable.comp hz) (measurableSet_singleton _)
  have hd : Measurable (fun x : Ω × Ω => divisibilityWeight ℝ s.val (P.z x.1) i.val) :=
    measurable_const.ite hz0 measurable_const
  have hb : Measurable (fun x => blockWeight L (z x)) :=
    (CodingWeight.measurable_weight L.law L.w₀).comp hz
  have hw := CodingObservable.letter_properties O (i.val : ℤ)
  have hw' := hw.1.aemeasurable.mono_ac
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData (longCutoff a L.T))
  have hδ : AEMeasurable (fun x => delta O (N.val * (rowScale a).val) x i) ν :=
    continuous_abs.measurable.comp_aemeasurable
      ((hw'.comp_quasiMeasurePreserving h₁.quasiMeasurePreserving).sub
        (hw'.comp_quasiMeasurePreserving h₂.quasiMeasurePreserving))
  apply Integrable.of_bound (((hd.aemeasurable.mul (hb.aemeasurable.mul hδ)).mul
    (hW.comp hz).aemeasurable).aestronglyMeasurable) ((s.val : ℝ) * (L.M * 2) * C)
  apply Eventually.of_forall
  intro x
  have hd₁ : |divisibilityWeight ℝ s.val (P.z x.1) i.val| ≤ (s.val : ℝ) := by
    unfold divisibilityWeight
    split <;> simp
  have hb₁ : |blockWeight L (z x)| ≤ L.M := by
    rw [abs_of_nonneg (CodingCode.weight_nonneg L _)]
    exact L.weight_le _
  have hδ₁ : |delta O (N.val * (rowScale a).val) x i| ≤ 2 := by
    unfold delta
    rw [abs_abs]
    change |letter O _ x.1 - letter O _ x.2| ≤ 2
    exact (abs_sub _ _).trans (by linarith [hw.2.2 x.1, hw.2.2 x.2])
  simp only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, abs_mul]
  exact mul_le_mul
    (mul_le_mul hd₁ (mul_le_mul hb₁ hδ₁ (abs_nonneg _) (L.M_ge_one.trans' zero_le_one))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _))
    (hC _) (abs_nonneg _) (by have := L.M_ge_one; positivity)

private theorem rowGap_weight_integrable (L : Block P N) (O : Observable P) (a : Table κ N.val)
    {ν : Measure (Ω × Ω)}
    (h₁ : MeasurePreserving Prod.fst ν (longMeasure (P := P) a L.T))
    (h₂ : MeasurePreserving Prod.snd ν (longMeasure (P := P) a L.T))
    (s : ℕ+) (F : Finset Nat.Primes) :
    Integrable (rowGap L O (rowScale a) s (weight F)) ν :=
  rowGap_integrable L O a h₁ h₂ s _ (weight_measurable F) _
    (fun z => by rw [abs_of_nonneg (weight_nonneg_bound F z).1]
                 exact (weight_nonneg_bound F z).2)

private theorem tableAverage_mono {n : ℕ} {f g : Table κ n → ℝ}
    (h : ∀ a, f a ≤ g a) : tableAverage f ≤ tableAverage g := by
  unfold tableAverage
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (h a) (CodingTable.tableMassNonnegative κ n a)

private theorem tableAverage_const_mul {n : ℕ} (f : Table κ n → ℝ) (c : ℝ) :
    tableAverage (fun a => c * f a) = c * tableAverage f := by
  unfold tableAverage
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem firstSecond_conditional (hWeighted : weightedFinalStatement.{u}) :
    firstSecondStatement.{u} := by
  intro κ hκ hκ₁ B hB E hE Ω mΩ P length O L hL ν hν A d hd
  have hlim := hWeighted κ hκ hκ₁ B hB E hE O L hL ν hν A
  apply squeeze_zero (g := fun n => (d.val : ℝ) *
      tableAverage fun a : Table κ (length n).val =>
        ∑ p : D a (lastLevel hκ), ((D a (lastLevel hκ)).card : ℝ)⁻¹ *
          (∫ x, rowGap (L n) O (rowScale a) ⟨p.val.val, p.val.property.pos⟩
            (weight (testPrimes B (scale a) A)) x ∂ν n a))
  · intro n
    refine le_trans (show 0 ≤ tableAverage (fun _ : Table κ (length n).val => 0) by
      simp [tableAverage]) (tableAverage_mono ?_)
    intro a
    exact Finset.sum_nonneg fun v _ => mul_nonneg (by positivity)
      (integral_nonneg fun x => rowGap_nonneg _ _ _ _ _ (fun z =>
        (weight_nonneg_bound _ z).1) x)
  · intro n
    rw [← tableAverage_const_mul]
    apply tableAverage_mono
    intro a
    let F := D a (lastLevel hκ)
    let G := testPrimes B (scale a) A
    letI : IsProbabilityMeasure (longMeasure (P := P) a (L n).T) := P.probability _
    obtain ⟨h₁, h₂⟩ := pair_marginals (hν n a)
    let term (s : ℕ+) (H : Finset Nat.Primes) := rowGap (L n) O (rowScale a) s (weight H)
    let step (q : Nat.Primes) : ℕ+ := ⟨q.val, q.property.pos⟩
    change (∑ v : G, (G.card : ℝ)⁻¹ * ∫ x, term (d * step v.val) F x ∂ν n a) ≤
      (d.val : ℝ) * (∑ p : F, (F.card : ℝ)⁻¹ * ∫ x, term (step p.val) G x ∂ν n a)
    have hi (s : ℕ+) (H : Finset Nat.Primes) := rowGap_weight_integrable (L n) O a h₁ h₂ s H
    calc
      _ ≤ (d.val : ℝ) * (∑ v : G, (G.card : ℝ)⁻¹ * ∫ x, term (step v.val) F x ∂ν n a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro v _
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← integral_const_mul]
        exact integral_mono (hi _ _) ((hi _ _).const_mul _) (row_dilate_le _ _ _ _ _ _
          (fun z => (weight_nonneg_bound _ z).1))
      _ = _ := by
        congr 1
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ (fun _ _ => (hi _ _).const_mul _),
          ← integral_finsetSum _ (fun _ _ => (hi _ _).const_mul _)]
        exact integral_congr_ae (Eventually.of_forall (row_exchange _ _ _ _ _))
  · simpa using tendsto_const_nhds.mul hlim

private theorem lintegral_kernel_diagonal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (c : @Kernel Ω Ω m mΩ) [IsMarkovKernel c]
    (hc : (μ.trim hm) ⊗ₘ c =
      @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ)
    {f : Ω × Ω → ℝ≥0∞} (hf : @Measurable _ _ (m.prod mΩ) _ f) :
    (∫⁻ t, ∫⁻ y, f (t,y) ∂(c t) ∂(μ.trim hm)) = ∫⁻ t, f (t,t) ∂μ := by
  rw [← Measure.lintegral_compProd hf, hc]
  exact @lintegral_map Ω (Ω × Ω) mΩ (m.prod mΩ) μ f Function.diag hf
    ((measurable_id'' hm).prodMk measurable_id)

private theorem refined_product {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m m' : MeasurableSpace Ω} (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (hle : m ≤ m')
    (b : @Kernel Ω Ω m mΩ) [IsMarkovKernel b]
    (c : @Kernel Ω Ω m' mΩ) [IsMarkovKernel c]
    (hb : (μ.trim hm) ⊗ₘ b =
      @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ)
    (hc : (μ.trim hm') ⊗ₘ c =
      @Measure.map Ω (Ω × Ω) mΩ (m'.prod mΩ) Function.diag μ) :
    @Measure.snd Ω (Ω × Ω) m' (mΩ.prod mΩ)
      ((μ.trim hm') ⊗ₘ (c ×ₖ b.comap id (measurable_id'' hle))) =
      @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (b ×ₖ b)) := by
  letI := mΩ
  apply Measure.ext_prod
  intro s t hs ht
  rw [@Measure.snd_apply Ω (Ω × Ω) m' (mΩ.prod mΩ) _ _ (hs.prod ht),
    @Measure.snd_apply Ω (Ω × Ω) m (mΩ.prod mΩ) _ _ (hs.prod ht),
    Measure.compProd_apply (measurable_snd (hs.prod ht)),
    Measure.compProd_apply (measurable_snd (hs.prod ht))]
  change @lintegral Ω m' (μ.trim hm')
    (fun x => (c ×ₖ b.comap id (measurable_id'' hle)) x (s ×ˢ t)) =
    @lintegral Ω m (μ.trim hm) (fun x => (b ×ₖ b) x (s ×ˢ t))
  simp only [Kernel.prod_apply_prod, Kernel.comap_apply, id_eq]
  let f := fun x : Ω × Ω => s.indicator (fun _ => (1 : ℝ≥0∞)) x.2 * b x.1 t
  have hfm : @Measurable _ _ (m.prod mΩ) _ f :=
    ((measurable_const.indicator hs).comp measurable_snd).mul
      ((b.measurable_coe ht).comp measurable_fst)
  have hfm' : @Measurable _ _ (m'.prod mΩ) _ f :=
    ((measurable_const.indicator hs).comp measurable_snd).mul
      (((b.measurable_coe ht).mono hle le_rfl).comp measurable_fst)
  calc
    _ = ∫⁻ x, ∫⁻ y, f (x,y) ∂c x ∂μ.trim hm' := by
      congr 1
      funext x
      simp only [f]
      rw [lintegral_mul_const _ (measurable_const.indicator hs), lintegral_indicator hs]
      simp
    _ = ∫⁻ x, f (x,x) ∂μ := lintegral_kernel_diagonal hm' c hc hfm'
    _ = ∫⁻ x, ∫⁻ y, f (x,y) ∂b x ∂μ.trim hm :=
      (lintegral_kernel_diagonal hm b hb hfm).symm
    _ = _ := by
      congr 1
      funext x
      simp only [f]
      rw [lintegral_mul_const _ (measurable_const.indicator hs), lintegral_indicator hs]
      simp

private theorem triple_projections {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (b c : @Kernel Ω Ω m mΩ) [IsMarkovKernel b] [IsMarkovKernel c] :
    letI := mΩ
    let ξ := @Measure.snd Ω ((Ω × Ω) × Ω) m ((mΩ.prod mΩ).prod mΩ)
      ((μ.trim hm) ⊗ₘ ((c ×ₖ b) ×ₖ c))
    let ν := @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (c ×ₖ b))
    ξ.map Prod.fst = ν ∧
      ξ.map (fun x => (x.2, x.1.2)) = ν ∧
      ξ.map (fun x => (x.1.1, x.2)) =
        @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (c ×ₖ c)) := by
  letI := mΩ
  intro ξ ν
  letI : IsFiniteMeasure ξ := by dsimp [ξ]; infer_instance
  constructor
  · apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.map_apply measurable_fst (hs.prod ht)]
    rw [show Prod.fst ⁻¹' (s ×ˢ t) = (s ×ˢ t) ×ˢ (Set.univ : Set Ω) by
      ext x; simp]
    dsimp [ξ, ν]
    simp only [Measure.snd_compProd, Measure.bind_apply ((hs.prod ht).prod .univ)
      ((c ×ₖ b) ×ₖ c).aemeasurable, Measure.bind_apply (hs.prod ht) (c ×ₖ b).aemeasurable,
      Kernel.prod_apply_prod, measure_univ, mul_one]
  constructor
  · apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
    rw [show (fun x : (Ω × Ω) × Ω => (x.2, x.1.2)) ⁻¹' (s ×ˢ t) =
      (Set.univ ×ˢ t) ×ˢ s by ext x; simp [and_comm]]
    dsimp [ξ, ν]
    simp only [Measure.snd_compProd, Measure.bind_apply ((MeasurableSet.univ.prod ht).prod hs)
      ((c ×ₖ b) ×ₖ c).aemeasurable, Measure.bind_apply (hs.prod ht) (c ×ₖ b).aemeasurable,
      Kernel.prod_apply_prod, measure_univ, one_mul, mul_comm]
  · apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
    rw [show (fun x : (Ω × Ω) × Ω => (x.1.1, x.2)) ⁻¹' (s ×ˢ t) =
      (s ×ˢ Set.univ) ×ˢ t by ext x; simp]
    dsimp [ξ]
    simp only [Measure.snd_compProd, Measure.bind_apply ((hs.prod MeasurableSet.univ).prod ht)
      ((c ×ₖ b) ×ₖ c).aemeasurable, Measure.bind_apply (hs.prod ht) (c ×ₖ c).aemeasurable,
      Kernel.prod_apply_prod, measure_univ, mul_one]

/-- The events on which a pair of samples agree almost surely. -/
@[instance_reducible] private def sharedEvents (ν : Measure (Ω × Ω)) : MeasurableSpace Ω where
  MeasurableSet' s := (Prod.fst ⁻¹' s) =ᵐ[ν] (Prod.snd ⁻¹' s)
  measurableSet_empty := by simp
  measurableSet_compl := fun _ h => h.compl
  measurableSet_iUnion := fun _ h => by
    simpa only [Set.preimage_iUnion] using Filter.EventuallyEqSet.countable_iUnion h

private theorem diagonal_pair_shares {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (c : @Kernel Ω Ω m mΩ) [IsMarkovKernel c]
    (hc : (μ.trim hm) ⊗ₘ c =
      @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ) :
    letI := mΩ
    m ≤ sharedEvents (@Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ)
      ((μ.trim hm) ⊗ₘ (c ×ₖ c))) := by
  letI := mΩ
  intro S hS
  let hT := hm S hS
  have hms : @MeasurableSet _ (m.prod mΩ) {t : Ω × Ω | t.1 ∈ S ↔ t.2 ∈ S} :=
    (measurable_fst hS).iff (measurable_snd hT)
  have hmt : MeasurableSet {t : Ω × Ω | t.1 ∈ S ↔ t.2 ∈ S} :=
    (measurable_fst hT).iff (measurable_snd hT)
  have hdiag : @Filter.Eventually (Ω × Ω) (fun t => t.1 ∈ S ↔ t.2 ∈ S)
      (ae (@Measure.compProd Ω Ω m mΩ (μ.trim hm) c)) := by
    rw [hc]
    have hdm : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
      (measurable_id'' hm).prodMk measurable_id
    exact (@ae_map_iff Ω (Ω × Ω) mΩ (m.prod mΩ) μ Function.diag
      (@Measurable.aemeasurable _ _ mΩ (m.prod mΩ) _ μ hdm) _ hms).mpr
      (Eventually.of_forall fun _ => Iff.rfl)
  have hone := Measure.ae_ae_of_ae_compProd hdiag
  change (Prod.fst ⁻¹' S) =ᵐ[@Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ)
    ((μ.trim hm) ⊗ₘ (c ×ₖ c))] (Prod.snd ⁻¹' S)
  have hmapped := @ae_map_iff (Ω × (Ω × Ω)) (Ω × Ω) (m.prod (mΩ.prod mΩ))
    (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (c ×ₖ c)) Prod.snd measurable_snd.aemeasurable
    (fun x => x.1 ∈ S ↔ x.2 ∈ S) hmt
  refine Eventually.mono (hmapped.mpr ?_) (fun x hx => propext hx)
  apply Measure.ae_compProd_of_ae_ae (measurable_snd
    hmt)
  filter_upwards [hone] with t ht
  rw [Kernel.prod_apply, Measure.ae_prod_iff_ae_ae
    hmt]
  filter_upwards [ht] with x hx
  filter_upwards [ht] with y hy
  exact hx.symm.trans hy

private theorem encode_shared {ν : Measure (Ω × Ω)} {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {f : Ω → α} (hf : Measurable[sharedEvents ν] f) :
    ∀ᵐ x ∂ν, f x.1 = f x.2 := by
  have h (y : α) : ∀ᵐ x ∂ν, f x.1 = y ↔ f x.2 = y := by
    have hy := hf (measurableSet_singleton y)
    change (Prod.fst ⁻¹' (f ⁻¹' {y})) =ᵐ[ν] (Prod.snd ⁻¹' (f ⁻¹' {y})) at hy
    filter_upwards [hy] with x hx
    change (f x.1 ∈ ({y} : Set α)) = (f x.2 ∈ ({y} : Set α)) at hx
    simpa only [Set.mem_singleton_iff] using iff_of_eq hx
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact ((hx (f x.1)).mp rfl).symm

private theorem shared_of_ae {ν : Measure (Ω × Ω)} {α : Type*} [MeasurableSpace α]
    {f : Ω → α} (hf : ∀ᵐ x ∂ν, f x.1 = f x.2) :
    MeasurableSpace.comap f inferInstance ≤ sharedEvents ν := by
  rintro S ⟨T, hT, rfl⟩
  filter_upwards [hf] with x hx
  simp only [Set.mem_preimage, hx]

private theorem third_properties {μ : Measure Ω} [IsProbabilityMeasure μ]
    {info : MeasurableSpace Ω} {k : ℕ} {α : Ω → Fin k}
    {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)}
    {ξ : @Measure ((Ω × Ω) × Ω) ((mΩ.prod mΩ).prod mΩ)}
    (hξ : @ThirdCoupling Ω mΩ μ info k α ν ξ) :
    letI := mΩ
    let ν₁₃ := ξ.map (fun x => (x.1.1, x.2))
    ξ.map Prod.fst = ν ∧ ξ.map (fun x => (x.2, x.1.2)) = ν ∧
    MeasurePreserving Prod.fst ν₁₃ μ ∧ MeasurePreserving Prod.snd ν₁₃ μ ∧
    info ⊔ MeasurableSpace.comap α inferInstance ≤ sharedEvents ν₁₃ := by
  obtain ⟨m, hm, hforward, hback, b, hb, hdiag, hpair, hm', c, hc, hdiag', rfl⟩ := hξ
  letI := mΩ
  let m' := m ⊔ MeasurableSpace.comap α inferInstance
  letI := mΩ
  have hle : m ≤ m' := le_sup_left
  let b' := b.comap id (measurable_id'' hle)
  obtain ⟨h12, h32, h13⟩ := triple_projections (μ := μ) hm' b' c
  have hp := (refined_product (μ := μ) hm hm' hle b c hdiag hdiag').trans hpair
  refine ⟨h12.trans hp, h32.trans hp, ?_⟩
  rw [h13]
  have hs := diagonal_pair_shares (μ := μ) hm' c hdiag'
  let ρ := @Measure.snd Ω (Ω × Ω) m' (mΩ.prod mΩ) ((μ.trim hm') ⊗ₘ (c ×ₖ c))
  have hcpl : @ConditionalPair Ω mΩ μ m' ρ :=
    ⟨m', hm', fun S h => ⟨S, h, EventuallyEq.rfl⟩, fun S h => ⟨S, h, EventuallyEq.rfl⟩,
      c, hc, hdiag', rfl⟩
  obtain ⟨h₁, h₃⟩ := pair_marginals hcpl
  refine ⟨h₁, h₃, sup_le ?_ (le_sup_right.trans hs)⟩
  intro S hS
  obtain ⟨T, hT, hST⟩ := hforward S hS
  have hfst : (Prod.fst ⁻¹' S) =ᵐ[ρ] (Prod.fst ⁻¹' T) :=
    h₁.quasiMeasurePreserving.ae hST
  have hsnd : (Prod.snd ⁻¹' S) =ᵐ[ρ] (Prod.snd ⁻¹' T) :=
    h₃.quasiMeasurePreserving.ae hST
  exact hfst.trans ((hs T ((le_sup_left : m ≤ m') T hT)).trans hsnd.symm)

open private phaseOfCoordinates measurable_phaseOfCoordinates phaseOfCoordinates_eval
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
open private blockWeight_congr weight_congr from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame

private theorem phase_low (P : PrefixModel Ω) (d : ℕ+) (hd : d.val ≤ N.val) :
    Measurable[P.toPrefixData.lowPrimeInformation N.val] (samplePhase P.toPrefixData d) := by
  letI : NeZero d.val := ⟨d.property.ne'⟩
  let T : Set Nat.Primes := {p | (p.val : ℝ) ≤ N.val}
  have hT (p : d.val.primeFactors) : ProfiniteInt.primeIndex p ∈ T := by
    change ((p.val : ℕ) : ℝ) ≤ N.val
    exact_mod_cast (Nat.le_of_dvd d.property (Nat.dvd_of_mem_primeFactors p.property)).trans hd
  let read (r : ZMod d.val) : Fin d.val := ⟨r.val, ZMod.val_lt _⟩
  have hm : Measurable[P.toPrefixData.lowPrimeInformation N.val]
      (fun x (p : T) => P.z x p.val) := by
    refine @measurable_pi_iff _ _ _ (P.toPrefixData.lowPrimeInformation N.val) _ _ |>.mpr
      fun p => ?_
    exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup
      (fun p : T => MeasurableSpace.comap (fun x => P.z x p.val) inferInstance) p))
  have hh := (measurable_of_countable read).comp
    ((measurable_phaseOfCoordinates T d.val hT).comp hm)
  convert hh using 1
  funext x
  exact congrArg read (phaseOfCoordinates_eval T d.val hT (P.z x)).symm

private theorem samplePhase_injective_residue (P : PrefixModel Ω) (s : ℕ+) (x y : Ω)
    (h : samplePhase P.toPrefixData s x = samplePhase P.toPrefixData s y) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    ProfiniteInt.residue s.val (P.z x) = ProfiniteInt.residue s.val (P.z y) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  exact neg_injective (ZMod.val_injective s.val (congrArg Fin.val h))

private theorem shared_step {ν : Measure (Ω × Ω)} (P : PrefixModel Ω) (d v : ℕ+)
    (hcop : d.val.Coprime v.val)
    (hd : ∀ᵐ x ∂ν, samplePhase P.toPrefixData d x.1 = samplePhase P.toPrefixData d x.2)
    (hv : ∀ᵐ x ∂ν, samplePhase P.toPrefixData v x.1 = samplePhase P.toPrefixData v x.2) :
    ∀ᵐ x ∂ν, samplePhase P.toPrefixData (d * v) x.1 =
      samplePhase P.toPrefixData (d * v) x.2 := by
  letI : NeZero d.val := ⟨d.property.ne'⟩
  letI : NeZero v.val := ⟨v.property.ne'⟩
  letI : NeZero (d.val * v.val) := ⟨Nat.mul_ne_zero d.property.ne' v.property.ne'⟩
  filter_upwards [hd, hv] with x hdx hvx
  let e := ZMod.chineseRemainder hcop
  have hfst : (RingHom.fst (ZMod d.val) (ZMod v.val)).comp e.toRingHom =
      ZMod.castHom (dvd_mul_right d.val v.val) (ZMod d.val) := RingHom.ext_zmod _ _
  have hsnd : (RingHom.snd (ZMod d.val) (ZMod v.val)).comp e.toRingHom =
      ZMod.castHom (dvd_mul_left v.val d.val) (ZMod v.val) := RingHom.ext_zmod _ _
  have he (z : ProfiniteInt) : e (ProfiniteInt.residue (d.val * v.val) z) =
      (ProfiniteInt.residue d.val z, ProfiniteInt.residue v.val z) := by
    apply Prod.ext
    · exact (DFunLike.congr_fun hfst _).trans (ProfiniteInt.residue_compatible _ _ _ _)
    · exact (DFunLike.congr_fun hsnd _).trans (ProfiniteInt.residue_compatible _ _ _ _)
  have hz : ProfiniteInt.residue (d.val * v.val) (P.z x.1) =
      ProfiniteInt.residue (d.val * v.val) (P.z x.2) := by
    apply e.injective
    rw [he, he, samplePhase_injective_residue P d _ _ hdx,
      samplePhase_injective_residue P v _ _ hvx]
  apply Fin.ext
  change (-ProfiniteInt.residue (d.val * v.val) (P.z x.1)).val =
    (-ProfiniteInt.residue (d.val * v.val) (P.z x.2)).val
  rw [hz]

private theorem shared_blockWeight {ν : Measure (Ω × Ω)} (L : Block P N) (p : ℕ+)
    (h : P.toPrefixData.lowPrimeInformation N.val ≤ sharedEvents ν) :
    ∀ᵐ x ∂ν, ∀ i : Fin (N.val * p.val),
      blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
      blockWeight L (P.z x.2 + (i.val : ProfiniteInt)) := by
  have hs (q : ↥L.primes) : ∀ᵐ x ∂ν, P.z x.1 q.val = P.z x.2 q.val := by
    let q' : {q : Nat.Primes // (q.val : ℝ) ≤ N.val} :=
      ⟨q.val, by exact_mod_cast L.primes_le q.val q.property⟩
    have hq : MeasurableSpace.comap (fun x => P.z x q.val) inferInstance ≤ sharedEvents ν :=
      (le_sup_of_le_right (le_iSup (fun q : {q : Nat.Primes // (q.val : ℝ) ≤ N.val} =>
        MeasurableSpace.comap (fun x => P.z x q.val) inferInstance) q')).trans h
    have hm (j : ℕ) : Measurable[sharedEvents ν]
        (fun x => LocalUniformity.Compatible.residue q.val.val j (P.z x q.val)) :=
      (@LocalUniformity.Compatible.Results.residue_continuous q.val.val
        ⟨q.val.property⟩ j).measurable.comp (Measurable.of_comap_le hq)
    filter_upwards [ae_all_iff.mpr fun j => encode_shared (hm j)] with x hx
    exact PadicInt.ext_of_toZModPow.mp hx
  filter_upwards [ae_all_iff.mpr hs] with x hx i
  apply blockWeight_congr L
  intro q hq
  change P.z x.1 q + _ = P.z x.2 q + _
  rw [hx ⟨q, hq⟩]

private theorem shared_finalWeight {ν : Measure (Ω × Ω)} (a : Table κ N.val) (hκ : 0 < κ)
    (O : Observable P) (h : information O a hκ ≤ sharedEvents ν) :
    ∀ᵐ x ∂ν, ∀ i : Fin (N.val * scale a),
      weight (D a (lastLevel hκ)) (P.z x.1 + (i.val : ProfiniteInt)) =
      weight (D a (lastLevel hκ)) (P.z x.2 + (i.val : ProfiniteInt)) := by
  have hp (q : D a (lastLevel hκ)) : ∀ᵐ x ∂ν,
      samplePhase P.toPrefixData ⟨q.val.val, q.val.property.pos⟩ x.1 =
      samplePhase P.toPrefixData ⟨q.val.val, q.val.property.pos⟩ x.2 := by
    have hq : q.val ∈ internalPrimes a := Finset.mem_biUnion.mpr
      ⟨lastLevel hκ, Finset.mem_univ _, Finset.mem_union_right _ q.property⟩
    apply encode_shared
    exact Measurable.of_comap_le ((le_sup_of_le_left (le_sup_of_le_right
      (le_iSup _ (⟨q.val, hq⟩ : ↥(internalPrimes a))))).trans h)
  filter_upwards [ae_all_iff.mpr hp] with x hx i
  apply weight_congr
  intro q hq
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  have he := samplePhase_injective_residue P ⟨q.val, q.property.pos⟩ _ _ (hx ⟨q, hq⟩)
  change ProfiniteInt.residue q.val (P.z x.1) = ProfiniteInt.residue q.val (P.z x.2) at he
  unfold ProfiniteInt.Divides
  simp only [map_add, he]

private theorem rowGap_triangle (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (hW : ∀ z, 0 ≤ W z) (x : (Ω × Ω) × Ω)
    (hphase : samplePhase P.toPrefixData s x.1.1 = samplePhase P.toPrefixData s x.2)
    (hU : ∀ i : Fin (N.val * p.val), blockWeight L (P.z x.1.1 + (i.val : ProfiniteInt)) =
      blockWeight L (P.z x.2 + (i.val : ProfiniteInt)))
    (hWs : ∀ i : Fin (N.val * p.val), W (P.z x.1.1 + (i.val : ProfiniteInt)) =
      W (P.z x.2 + (i.val : ProfiniteInt))) :
    rowGap L O p s W (x.1.1, x.2) ≤
      rowGap L O p s W x.1 + rowGap L O p s W (x.2, x.1.2) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  simp only [rowGap, rowAverage, CodingRows.rowIndicesAtPhase]
  change CodingRows.phase s.val (P.z x.1.1) = CodingRows.phase s.val (P.z x.2) at hphase
  rw [← hphase, ← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  simp only [← hU i, ← hWs i, delta]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_le _ (word O _ x.1.2 i) _).trans_eq (by rw [abs_sub_comm (word O _ x.1.2 i)]))
    (mul_nonneg (CodingCode.weight_nonneg L _) (hW _))

private theorem third_row_bound (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (hκ : 0 < κ) (d : ℕ+) (v : Nat.Primes)
    (hd : d.val ≤ N.val) (hvd : d.val.Coprime v.val)
    {ν : Measure (Ω × Ω)} {ξ : Measure ((Ω × Ω) × Ω)}
    (hν : TableCoupling O a hκ L.T ν)
    (hξ : ThirdCoupling (longMeasure (P := P) a L.T) (information O a hκ)
      (samplePhase P.toPrefixData ⟨v.val, v.property.pos⟩) ν ξ) :
    let s := d * ⟨v.val, v.property.pos⟩
    let W := weight (D a (lastLevel hκ))
    (∫ x, rowGap L O (rowScale a) s W x ∂ξ.map (fun x => (x.1.1, x.2))) ≤
      2 * (∫ x, rowGap L O (rowScale a) s W x ∂ν) := by
  intro s W
  let μ := longMeasure (P := P) a L.T
  letI : IsProbabilityMeasure μ := P.probability _
  let proj₁₃ := fun x : (Ω × Ω) × Ω => (x.1.1, x.2)
  let proj₃₂ := fun x : (Ω × Ω) × Ω => (x.2, x.1.2)
  let ν₁₃ := ξ.map proj₁₃
  obtain ⟨h12, h32, h₁, h₃, hshare⟩ := third_properties (μ := μ) hξ
  have hInfo : information O a hκ ≤ sharedEvents ν₁₃ := le_sup_left.trans hshare
  have hLow : P.toPrefixData.lowPrimeInformation N.val ≤ sharedEvents ν₁₃ :=
    le_sup_left.trans (le_sup_left.trans hInfo)
  have hd' := encode_shared ((phase_low P d hd).mono hLow le_rfl)
  have hv' : ∀ᵐ x ∂ν₁₃, samplePhase P.toPrefixData ⟨v.val, v.property.pos⟩ x.1 =
      samplePhase P.toPrefixData ⟨v.val, v.property.pos⟩ x.2 :=
    encode_shared (Measurable.of_comap_le (le_sup_right.trans hshare))
  have hs := shared_step P d ⟨v.val, v.property.pos⟩ hvd hd' hv'
  have hU := shared_blockWeight L (rowScale a) hLow
  have hW := shared_finalWeight a hκ O hInfo
  let h13 : MeasurePreserving proj₁₃ ξ ν₁₃ := ⟨by fun_prop, rfl⟩
  let hf : MeasurePreserving Prod.fst ξ ν := ⟨measurable_fst, h12⟩
  let hg : MeasurePreserving proj₃₂ ξ ν := ⟨by fun_prop, h32⟩
  obtain ⟨hν₁, hν₂⟩ := pair_marginals hν
  let G := rowGap L O (rowScale a) s W
  have hi : Integrable G ν := rowGap_weight_integrable _ _ _ hν₁ hν₂ _ _
  have hi13 : Integrable G ν₁₃ := rowGap_weight_integrable _ _ _ h₁ h₃ _ _
  rw [show (∫ x, G x ∂ν₁₃) = ∫ x, G (proj₁₃ x) ∂ξ from
    integral_map h13.measurable.aemeasurable hi13.aestronglyMeasurable, two_mul]
  have hintegral₁₂ : (∫ x, G (Prod.fst x) ∂ξ) = ∫ x, G x ∂ν :=
    (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hi.aestronglyMeasurable)).symm.trans
      (congrArg (fun μ => ∫ x, G x ∂μ) hf.map_eq)
  have hintegral₃₂ : (∫ x, G (proj₃₂ x) ∂ξ) = ∫ x, G x ∂ν :=
    (integral_map hg.measurable.aemeasurable (hg.map_eq.symm ▸ hi.aestronglyMeasurable)).symm.trans
      (congrArg (fun μ => ∫ x, G x ∂μ) hg.map_eq)
  have hsum : (∫ x, G x ∂ν) + (∫ x, G x ∂ν) =
      (∫ x, G (Prod.fst x) ∂ξ) + (∫ x, G (proj₃₂ x) ∂ξ) :=
    congrArg₂ (· + ·) hintegral₁₂.symm hintegral₃₂.symm
  rw [hsum]
  have hif := (hf.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hig := (hg.integrable_comp hi.aestronglyMeasurable).mpr hi
  change _ ≤ (∫ x, (G ∘ Prod.fst) x ∂ξ) + (∫ x, (G ∘ proj₃₂) x ∂ξ)
  rw [← integral_add hif hig]
  apply integral_mono_ae ((h13.integrable_comp hi13.aestronglyMeasurable).mpr hi13) (hif.add hig)
  filter_upwards [h13.quasiMeasurePreserving.ae hs, h13.quasiMeasurePreserving.ae hU,
      h13.quasiMeasurePreserving.ae hW] with x hx hy hz
  exact rowGap_triangle L O _ s W (fun z => (weight_nonneg_bound _ z).1) x hx hy hz

private theorem testGap_nonneg (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (B : ℕ) (A : TestFamily) (d : ℕ+)
    (ν : ↥(testPrimes B (scale a) A) → Measure (Ω × Ω)) (W : ProfiniteInt → ℝ)
    (hW : ∀ z, 0 ≤ W z) :
    0 ≤ testGap L O a B A d ν W :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (integral_nonneg fun x => rowGap_nonneg _ _ _ _ _ hW x)

private theorem firstThird_weighted (hWeighted : weightedFinalStatement.{u}) :
    ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
    ∀ (A : TestFamily) (d : ℕ+), d.val ∈ testDilates E A →
    ∀ ξ : ∀ n (a : Table κ (length n).val), ↥(testPrimes B (scale a) A) →
        Measure ((Ω × Ω) × Ω),
    (∀ n a v, ThirdCoupling (longMeasure (P := P) a (L n).T) (information O a hκ)
      (samplePhase P.toPrefixData ⟨v.val.val, v.val.property.pos⟩) (ν n a) (ξ n a v)) →
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        testGap (L n) O a B A d (fun v => (ξ n a v).map (fun x => (x.1.1, x.2)))
          (weight (D a (lastLevel hκ)))) atTop (𝓝 0) := by
  intro κ hκ hκ₁ B hB E hE Ω mΩ P length O L hL ν hν A d hd ξ hξ
  have hlim := firstSecond_conditional hWeighted κ hκ hκ₁ B hB E hE O L hL ν hν A d hd
  have hsep := hL.2.2.1.1.eventually (CodingFamilies.separation κ hκ hκ₁ B hB)
  have hlength := hL.2.2.1.1.eventually (eventually_ge_atTop d.val)
  refine squeeze_zero' (g := fun n => 2 * tableAverage fun a : Table κ (length n).val =>
    testGap (L n) O a B A d (fun _ => ν n a) (weight (D a (lastLevel hκ)))) ?_ ?_ ?_
  · exact Eventually.of_forall fun n =>
      (show 0 ≤ tableAverage (fun _ : Table κ (length n).val => 0) by simp [tableAverage]).trans
        (tableAverage_mono fun a => testGap_nonneg _ _ _ _ _ _ _ _
          (fun z => (weight_nonneg_bound _ z).1))
  · filter_upwards [hsep, hlength] with n hn hdn
    rw [← tableAverage_const_mul]
    apply tableAverage_mono
    intro a
    unfold testGap
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply third_row_bound _ _ _ _ _ _ hdn _ (hν n a) (hξ n a v)
    have hv := (hn a).2 (Sum.inr (Sum.inr A)) v.val v.property
    have hN : (length n).val ≤ (2 * (length n).val)^3 := by
      have hh : (2 * (length n).val) ≤ (2 * (length n).val)^3 :=
        Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    exact (v.val.property.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt d.property (hdn.trans_lt (hN.trans_lt hv)))).symm
  · simpa using tendsto_const_nhds.mul hlim

open CodingDescentSpec (background rowWord)
open CodingRowErrorSpec (rowWeightedError)
open CodingSampleSpec (offset envelope)
open private rowWord_aemeasurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowError
open private rowWord_bound measurePreserving_uncomplete from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSample

private def rowArray {X : Type*} (Z : X → ProfiniteInt) (p s : ℕ+)
    (f : X → Fin (N.val * p.val) → ℝ) (x : X) : ℝ :=
  haveI : NeZero s.val := ⟨s.property.ne'⟩
  haveI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.property.ne' p.property.ne'⟩
  rowAverage ℝ (N.val * p.val) s.val (Z x) (f x)

private theorem rowArray_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (Z : X → ProfiniteInt) (hZ : Measurable Z) (p s : ℕ+)
    (f : X → Fin (N.val * p.val) → ℝ) (hf : ∀ i, AEMeasurable (fun x => f x i) ν)
    (C : ℝ) (hC : ∀ x i, |f x i| ≤ C) : Integrable (rowArray Z p s f) ν := by
  classical
  letI : NeZero s.val := ⟨s.property.ne'⟩
  unfold rowArray rowAverage rowIndices
  simp only [Finset.sum_filter]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  have hm : MeasurableSet {x | ProfiniteInt.Divides s.val (Z x + (i.val : ProfiniteInt))} :=
    ((ProfiniteInt.continuous_residue s.val).measurable.comp (hZ.add_const _))
      (measurableSet_singleton _)
  have hi : Integrable (fun x => f x i) ν :=
    Integrable.of_bound (hf i).aestronglyMeasurable C
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x i)
  exact hi.indicator hm

private theorem decode_error_integrable (L : Block P N) (O : Observable P)
    (p s : ℕ+) (hps : p.val ≤ s.val) (W : ProfiniteInt → ℝ) (hm : Measurable W)
    (C : ℝ) (hC : ∀ z, |W z| ≤ C) :
    Integrable (rowWeightedError L p s O W) (P.M (scaleCutoff p L.T)) := by
  letI : IsProbabilityMeasure (P.M (scaleCutoff p L.T)) := P.probability _
  refine rowArray_integrable P.z P.measurable_z p s _ ?_ (L.M * C * 2) ?_
  · intro i
    have hV := (CodingObservable.letter_properties O (i.val : ℤ)).1.aemeasurable.mono_ac
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData (scaleCutoff p L.T))
    have hz := P.measurable_z.add_const (i.val : ProfiniteInt)
    exact (((CodingWeight.measurable_weight L.law L.w₀).comp hz).aemeasurable.mul
      (hm.comp hz).aemeasurable).mul (continuous_abs.measurable.comp_aemeasurable
        (hV.sub (rowWord_aemeasurable L O p s hps i)))
  · intro x i
    have hV := (CodingObservable.word_properties O (N.val * p.val)).2.2 x i
    have hB := rowWord_bound L O p s x i
    have hU : |blockWeight L (P.z x + (i.val : ProfiniteInt))| ≤ L.M := by
      rw [abs_of_nonneg (CodingCode.weight_nonneg L _)]
      exact L.weight_le _
    simp only [abs_mul, abs_abs]
    exact mul_le_mul (mul_le_mul hU (hC _) (abs_nonneg _) (zero_le_one.trans L.M_ge_one))
      ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
      (mul_nonneg (zero_le_one.trans L.M_ge_one) ((abs_nonneg _).trans (hC (P.z x))))

private theorem gap_of_decoded (a b c d W : ℝ) (hW : 0 ≤ W) :
    |a-b| ≤ W * |a-b| + (1-W) * |c-d| + (1+W) * (|a-c| + |b-d|) := by
  have hab : |a-b| ≤ |c-d| + (|a-c| + |b-d|) := by
    linarith [abs_sub_le a c b, abs_sub_le c d b, abs_sub_comm d b]
  have hcd : |c-d| ≤ |a-b| + (|a-c| + |b-d|) := by
    linarith [abs_sub_le c a d, abs_sub_le a b d, abs_sub_comm c a]
  have h := mul_le_mul_of_nonneg_left hcd hW
  linarith

private theorem deviation_eq (L : Block P N) (O : Observable P) (p s : ℕ+)
    (hps : p.val ≤ s.val) (W : ProfiniteInt → ℝ) (x : Ω × Ω) :
    deviation L p s W Prod.fst (decodedDifference L O p s Prod.fst Prod.snd) x =
      |rowArray (P.z ∘ Prod.fst) p s (fun y i =>
        blockWeight L (P.z y.1 + (i.val : ProfiniteInt)) *
          (W (P.z y.1 + (i.val : ProfiniteInt)) - 1) *
          |rowWord L O p s y.1 i - rowWord L O p s y.2 i|) x| := by
  classical
  letI : NeZero s.val := ⟨s.property.ne'⟩
  unfold deviation rowArray rowAverage
  simp only [Function.comp_apply, Nat.cast_mul]
  rw [← CodingSample.sum_offsets P N p s hps x.1]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : offset P s i x.1 < N.val * p.val <;>
    simp [envelope, decodedDifference, hi]

private theorem deviation_integrable (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (s : ℕ+) (F : Finset Nat.Primes) (hps : scale a ≤ s.val)
    {ν : Measure (Ω × Ω)}
    (h₁ : MeasurePreserving Prod.fst ν (longMeasure (P := P) a L.T))
    (h₃ : MeasurePreserving Prod.snd ν (longMeasure (P := P) a L.T)) :
    Integrable (fun x => deviation L (rowScale a) s (weight F) Prod.fst
      (decodedDifference L O (rowScale a) s Prod.fst Prod.snd) x) ν := by
  let p := rowScale a
  let W := weight F
  let μ := longMeasure (P := P) a L.T
  letI : IsProbabilityMeasure μ := P.probability _
  letI : IsProbabilityMeasure ν := ⟨calc
    ν Set.univ = (ν.map Prod.fst) Set.univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
    _ = 1 := by rw [h₁.map_eq]; exact measure_univ⟩
  let z := P.z ∘ (Prod.fst : Ω × Ω → Ω)
  let C := (F.card : ℝ)⁻¹ * ∑ q ∈ F, (q.val : ℝ)
  have hbound (z : ProfiniteInt) : |W z| ≤ C := by
    rw [abs_of_nonneg (weight_nonneg_bound F z).1]
    exact (weight_nonneg_bound F z).2
  change Integrable (fun x => deviation L p s W Prod.fst
    (decodedDifference L O p s Prod.fst Prod.snd) x) ν
  simp only [deviation_eq L O p s hps]
  apply Integrable.abs
  refine rowArray_integrable z (P.measurable_z.comp measurable_fst) p s _ ?_ (L.M * (C+1) * 2) ?_
  · intro i
    have hz : Measurable (fun x : Ω × Ω => P.z x.1 + (i.val : ProfiniteInt)) :=
      (P.measurable_z.comp measurable_fst).add_const _
    have hB := rowWord_aemeasurable L O p s hps i
    exact (((CodingWeight.measurable_weight L.law L.w₀).comp hz).aemeasurable.mul
      (((weight_measurable F).comp hz).aemeasurable.sub aemeasurable_const)).mul
        (continuous_abs.measurable.comp_aemeasurable
          ((hB.comp_quasiMeasurePreserving h₁.quasiMeasurePreserving).sub
            (hB.comp_quasiMeasurePreserving h₃.quasiMeasurePreserving)))
  · intro x i
    have hb₁ := rowWord_bound L O p s x.1 i
    have hb₂ := rowWord_bound L O p s x.2 i
    have hW' : |W (P.z x.1 + (i.val : ProfiniteInt)) - 1| ≤ C+1 :=
      (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add (hbound _) le_rfl)
    simp only [abs_mul, abs_abs]
    exact mul_le_mul (mul_le_mul
      (by rw [abs_of_nonneg (CodingCode.weight_nonneg L _)]; exact L.weight_le _)
      hW' (abs_nonneg _) (zero_le_one.trans L.M_ge_one))
      ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
      (mul_nonneg (zero_le_one.trans L.M_ge_one) ((abs_nonneg _).trans hW'))

private theorem remove_weight_bound (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (s : ℕ+) (F : Finset Nat.Primes) (hps : scale a ≤ s.val)
    {ν : Measure (Ω × Ω)}
    (h₁ : MeasurePreserving Prod.fst ν (longMeasure (P := P) a L.T))
    (h₃ : MeasurePreserving Prod.snd ν (longMeasure (P := P) a L.T))
    (hs : ∀ᵐ x ∂ν, samplePhase P.toPrefixData s x.1 = samplePhase P.toPrefixData s x.2)
    (hU : ∀ᵐ x ∂ν, ∀ i : Fin (N.val * scale a),
      blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
      blockWeight L (P.z x.2 + (i.val : ProfiniteInt)))
    (hW : ∀ᵐ x ∂ν, ∀ i : Fin (N.val * scale a),
      weight F (P.z x.1 + (i.val : ProfiniteInt)) = weight F (P.z x.2 + (i.val : ProfiniteInt))) :
    let p := rowScale a
    let W := weight F
    (∫ x, rowGap L O p s (fun _ => 1) x ∂ν) ≤
      (∫ x, rowGap L O p s W x ∂ν) +
      (∫ x, deviation L p s W Prod.fst (decodedDifference L O p s Prod.fst Prod.snd) x ∂ν) +
      2 * ((∫ y, rowWeightedError L p s O (fun _ => 1) y ∂longMeasure (P := P) a L.T) +
        (∫ y, rowWeightedError L p s O W y ∂longMeasure (P := P) a L.T)) := by
  intro p W
  let μ := longMeasure (P := P) a L.T
  let G := rowGap L O p s W
  let e₀ := rowWeightedError L p s O (fun _ => 1)
  let eW := rowWeightedError L p s O W
  let dev := deviation L p s W Prod.fst (decodedDifference L O p s Prod.fst Prod.snd)
  let C := (F.card : ℝ)⁻¹ * ∑ q ∈ F, (q.val : ℝ)
  have hbound (z : ProfiniteInt) : |W z| ≤ C := by
    rw [abs_of_nonneg (weight_nonneg_bound F z).1]
    exact (weight_nonneg_bound F z).2
  have hG : Integrable G ν := rowGap_weight_integrable _ _ _ h₁ h₃ s F
  have he₀ : Integrable e₀ μ := decode_error_integrable L O p s hps _ measurable_const 1
    (fun _ => abs_one.le)
  have heW : Integrable eW μ := decode_error_integrable L O p s hps _ (weight_measurable F) C hbound
  have hdev : Integrable dev ν := deviation_integrable L O a s F hps h₁ h₃
  have hmain : ∀ᵐ x ∂ν, rowGap L O p s (fun _ => 1) x ≤
      G x + dev x + ((e₀ x.1 + eW x.1) + (e₀ x.2 + eW x.2)) := by
    filter_upwards [hs, hU, hW] with x hxs hxU hxW
    rw [show dev x = _ from deviation_eq L O p s hps W x]
    refine le_trans ?_ (add_le_add (add_le_add le_rfl (neg_le_abs _)) le_rfl)
    simp only [rowArray, G, e₀, eW, rowGap, rowWeightedError,
      rowAverage, CodingRows.rowIndicesAtPhase, Function.comp_apply]
    change CodingRows.phase s.val (P.z x.1) = CodingRows.phase s.val (P.z x.2) at hxs
    rw [← hxs]
    simp only [← mul_neg, ← Finset.sum_neg_distrib, ← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have hwi : W (P.z x.1 + (i.val : ProfiniteInt)) = W (P.z x.2 + (i.val : ProfiniteInt)) :=
      hxW i
    simp only [← hxU i, ← hwi, delta, mul_one]
    have hh := gap_of_decoded (word O _ x.1 i) (word O _ x.2 i)
      (rowWord L O p s x.1 i) (rowWord L O p s x.2 i)
      (W (P.z x.1 + (i.val : ProfiniteInt))) (weight_nonneg_bound F _).1
    refine (mul_le_mul_of_nonneg_left hh (CodingCode.weight_nonneg L _)).trans_eq ?_
    ring
  have h₁₀ := (h₁.integrable_comp he₀.aestronglyMeasurable).mpr he₀
  have h₁W := (h₁.integrable_comp heW.aestronglyMeasurable).mpr heW
  have h₃₀ := (h₃.integrable_comp he₀.aestronglyMeasurable).mpr he₀
  have h₃W := (h₃.integrable_comp heW.aestronglyMeasurable).mpr heW
  have hint := integral_mono_ae
    (rowGap_integrable L O a h₁ h₃ s _ measurable_const 1 (fun _ => abs_one.le))
    ((hG.add hdev).add ((h₁₀.add h₁W).add (h₃₀.add h₃W))) hmain
  have hsplit : (∫ x : Ω × Ω, G x + dev x +
      ((e₀ x.1 + eW x.1) + (e₀ x.2 + eW x.2)) ∂ν) =
      (∫ x, G x ∂ν) + (∫ x, dev x ∂ν) +
      (((∫ x, (e₀ ∘ Prod.fst) x ∂ν) + (∫ x, (eW ∘ Prod.fst) x ∂ν)) +
        ((∫ x, (e₀ ∘ Prod.snd) x ∂ν) + (∫ x, (eW ∘ Prod.snd) x ∂ν))) := by
    simpa only [Pi.add_apply, Function.comp_apply] using
      (integral_add (hG.add hdev) ((h₁₀.add h₁W).add (h₃₀.add h₃W))).trans
        (congrArg₂ (· + ·) (integral_add hG hdev)
          ((integral_add (h₁₀.add h₁W) (h₃₀.add h₃W)).trans
            (congrArg₂ (· + ·) (integral_add h₁₀ h₁W) (integral_add h₃₀ h₃W))))
  simp only [Pi.add_apply, Function.comp_apply] at hint ⊢
  rw [hsplit] at hint
  have compIntegral (y : Ω × Ω → Ω) (hy : MeasurePreserving y ν μ)
      (e : Ω → ℝ) (he : Integrable e μ) :
      (∫ x, (e ∘ y) x ∂ν) = ∫ y, e y ∂μ := by
    have hh := integral_map hy.measurable.aemeasurable (hy.map_eq.symm ▸ he.aestronglyMeasurable)
    rw [hy.map_eq] at hh
    exact hh.symm
  have e₁₀ := compIntegral _ h₁ _ he₀
  have e₁W := compIntegral _ h₁ _ heW
  have e₃₀ := compIntegral _ h₃ _ he₀
  have e₃W := compIntegral _ h₃ _ heW
  simp only [Function.comp_apply] at e₁₀ e₁W e₃₀ e₃W hint
  rw [e₁₀, e₁W, e₃₀, e₃W] at hint
  linarith

private theorem sum_weighted_error {ι : Type*} [Fintype ι] (m g e : ι → ℝ)
    (R E : ℝ) (hm : ∑ x, m x = 1) :
    (∑ x, m x * (g x + R + 2 * (E + e x))) =
      (∑ x, m x * g x) + R + 2 * (E + ∑ x, m x * e x) := by
  have he (x : ι) : m x * (g x + R + 2 * (E + e x)) =
      m x * g x + m x * R + (2 * (m x * E) + 2 * (m x * e x)) := by ring
  simp only [he, Finset.sum_add_distrib]
  rw [mul_add 2, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hm, one_mul, one_mul,
    ← Finset.mul_sum]

private theorem testMass_normalized {F : Finset Nat.Primes} (hF : F.Nonempty) :
    (∑ _ : F, (F.card : ℝ)⁻¹) = 1 := by
  classical
  simp [Finset.card_ne_zero.mpr hF]

private theorem lastLevel_ne_zero (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1) :
    (lastLevel hκ).val ≠ 0 := by
  have hh : 1 < height κ := Nat.lt_ceil.mpr (by
    have : (1 : ℝ) < 400 / κ := (lt_div_iff₀ hκ).mpr (by linarith)
    simpa using this)
  simp only [lastLevel]
  omega

private theorem samplingWeight_single {a : Table κ N.val} {B : ℕ}
    (f : CodingFamiliesSpec.Family κ) :
    samplingWeight B a f none = weight (CodingFamiliesSpec.primes B a f) := by
  classical
  unfold samplingWeight familyWeight
  simp only [Option.map_none, Option.getD_none, mul_one]
  split
  · exact (CodingAveragedWeights.weight_eq_primeWeight _ ‹_›).symm
  · have he := Finset.not_nonempty_iff_eq_empty.mp ‹_›
    rw [he]
    funext z
    simp [CodingAveragedWeightsSpec.weight]

private theorem low_le_information (O : Observable P) (a : Table κ N.val) (hκ : 0 < κ) :
    P.toPrefixData.lowPrimeInformation N.val ≤ information O a hκ :=
  le_sup_left.trans le_sup_left

private theorem third_consistency (L : Block P N) (O : Observable P) (a : Table κ N.val)
    (hκ : 0 < κ) (d : ℕ+) (v : Nat.Primes)
    (hd : d.val ≤ N.val) (hvd : d.val.Coprime v.val)
    {ν : Measure (Ω × Ω)} {ξ : Measure ((Ω × Ω) × Ω)}
    (hξ : ThirdCoupling (longMeasure (P := P) a L.T) (information O a hκ)
      (samplePhase P.toPrefixData ⟨v.val, v.property.pos⟩) ν ξ) :
    let s := d * ⟨v.val, v.property.pos⟩
    let ρ := ξ.map (fun x => (x.1.1, x.2))
    let μ := longMeasure (P := P) a L.T
    MeasurePreserving Prod.fst ρ μ ∧ MeasurePreserving Prod.snd ρ μ ∧
      (∀ᵐ x ∂ρ, samplePhase P.toPrefixData s x.1 = samplePhase P.toPrefixData s x.2) ∧
      (∀ᵐ x ∂ρ, ∀ i : Fin (N.val * scale a),
        blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
        blockWeight L (P.z x.2 + (i.val : ProfiniteInt))) ∧
      (∀ᵐ x ∂ρ, ∀ i : Fin (N.val * scale a),
        weight (D a (lastLevel hκ)) (P.z x.1 + (i.val : ProfiniteInt)) =
        weight (D a (lastLevel hκ)) (P.z x.2 + (i.val : ProfiniteInt))) ∧
      background P N s ≤ sharedEvents ρ := by
  intro s ρ μ
  letI : IsProbabilityMeasure μ := P.probability _
  obtain ⟨_, _, h₁, h₃, hshare⟩ := third_properties (μ := μ) hξ
  have hInfo : information O a hκ ≤ sharedEvents ρ := le_sup_left.trans hshare
  have hLow := (low_le_information O a hκ).trans hInfo
  have hs := shared_step P d ⟨v.val, v.property.pos⟩ hvd
    (encode_shared ((phase_low P d hd).mono hLow le_rfl))
    (encode_shared (Measurable.of_comap_le (le_sup_right.trans hshare)))
  exact ⟨h₁, h₃, hs, shared_blockWeight L (rowScale a) hLow, shared_finalWeight a hκ O hInfo,
    sup_le hLow (shared_of_ae hs)⟩

theorem firstThird_conditional (hWeighted : weightedFinalStatement.{u}) :
    firstThirdStatement.{u} := by
  intro κ hκ hκ₁ B hB E hE Ω mΩ P length O L hL ν hν A d hd ξ hξ
  let f : CodingFamiliesSpec.Family κ := Sum.inr (Sum.inl ⟨lastLevel hκ,
    lastLevel_ne_zero κ hκ hκ₁⟩)
  let W (n) (a : Table κ (length n).val) := weight (D a (lastLevel hκ))
  let r : CodingSameSpec.RowChoice κ E := .test A d.val hd
  let ρ (n) (a : Table κ (length n).val) (v : ↥(testPrimes B (scale a) A)) :=
    (ξ n a v).map (fun x => (x.1.1, x.2))
  let s (v : Nat.Primes) : ℕ+ := d * ⟨v.val, v.property.pos⟩
  have hlim := firstThird_weighted hWeighted κ hκ hκ₁ B hB E hE O L hL ν hν A d hd ξ hξ
  refine ⟨hlim, ?_⟩
  obtain ⟨Cs, hCs, hsample⟩ :=
    CodingFamilySampling.pairedSampling.{u,u} κ hκ hκ₁ B hB E hE
  obtain ⟨Ce, hCe, hsame⟩ := CodingSame.allowedRows κ hκ hκ₁ B hB E hE
  obtain ⟨C₁, hC₁, hsteps⟩ := CodingFamilies.steps κ hκ hκ₁ B hB E hE
  have hlength := hL.2.2.1.1
  have hsep := hlength.eventually (CodingFamilies.separation κ hκ hκ₁ B hB)
  have hnormal := hlength.eventually (CodingTable.tableLawEventuallyNormalized κ hκ hκ₁)
  have hdN := hlength.eventually (eventually_ge_atTop d.val)
  have hcop := CodingFamilySampling.coprime κ B hB E hE O L hL
  let G n := tableAverage fun a : Table κ (length n).val =>
    testGap (L n) O a B A d (ρ n a) (W n a)
  let R n := Cs * rate κ (length n).val
  let E₀ n := (C₁ : ℝ)^2 * absoluteError (L n) O
  let EW n := Ce * Real.sqrt (absoluteError (L n) O)
  refine squeeze_zero' (g := fun n => G n + R n + 2 * (E₀ n + EW n)) ?_ ?_ ?_
  · exact Eventually.of_forall fun n =>
      (show 0 ≤ tableAverage (fun _ : Table κ (length n).val => 0) by simp [tableAverage]).trans
        (tableAverage_mono fun a => testGap_nonneg _ _ _ _ _ _ _ _ (fun _ => zero_le_one))
  · filter_upwards [hsample O L hL, hsep, hnormal, hdN, hcop, hlength.eventually hsteps,
      hlength.eventually hsame] with n hn hs hnrm hdlen hc hstep hsameN
    let T (a : Table κ (length n).val) := testPrimes B (scale a) A
    let F (a : Table κ (length n).val) := D a (lastLevel hκ)
    let J (a : Table κ (length n).val) (v : T a) :=
      ∫ y, rowWeightedError (L n) (rowScale a) (s v.val) O (W n a) y ∂
        longMeasure (P := P) a (L n).T
    let S (a : Table κ (length n).val) := ∑ v : T a, ((T a).card : ℝ)⁻¹ * J a v
    have hr (a) (v : T a) : RowStep a B E (s v.val) :=
      Or.inr ⟨A, d.val, hd, v.val, v.property, rfl⟩
    have hds (a) (v : T a) := (hstep a).2 A d.val hd v.val v.property
    have hlarge : (length n).val ≤ (2 * (length n).val)^3 := by
      have hh : 2 * (length n).val ≤ (2 * (length n).val)^3 :=
        le_self_pow₀ (by have hp := (length n).property; change 0 < (length n).val at hp; omega)
          (by decide)
      omega
    have hv (a) (v : T a) : d.val.Coprime v.val.val :=
      (v.val.property.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt d.property
        (hdlen.trans_lt (hlarge.trans_lt ((hs a).2 (Sum.inr (Sum.inr A)) v.val v.property))))).symm
    have hF (a) (v : T a) (q : Nat.Primes) (hq : q ∈ F a) : q.val.Coprime (s v.val).val := by
      apply q.property.coprime_iff_not_dvd.mpr
      have hqv : q ≠ v.val := by
        intro he
        exact Finset.disjoint_left.mp ((hs a).1 f (Sum.inr (Sum.inr A)) (by simp [f]))
          hq (he ▸ v.property)
      have hqd : d.val < q.val := hdlen.trans_lt (hlarge.trans_lt ((hs a).2 f q hq))
      exact q.property.not_dvd_mul (Nat.not_dvd_of_pos_of_lt d.property hqd)
        (fun hdvd => hqv (Nat.Primes.coe_nat_injective ((Nat.prime_dvd_prime_iff_eq
          q.property v.val.property).mp hdvd)))
    have hJ : tableAverage S ≤ EW n := by
      have hh := hsameN (length n) rfl (L n) O (.single f) r
        (fun a v q hq => q.property.coprime_iff_not_dvd.mp (hc a (s v.val) (hr a v) q hq))
        (fun a v q hq => q.property.coprime_iff_not_dvd.mp (hF a v q hq))
      have pEq (a : Table κ (length n).val) : CodingSameSpec.positiveNat (scale a) = rowScale a :=
        Subtype.ext (max_eq_right (rowScale a).property)
      have sEq (a : Table κ (length n).val) (v : T a) :
          CodingSameSpec.positiveNat (r.step B a v) = s v.val :=
        Subtype.ext (max_eq_right (s v.val).property)
      change _ ≤ Ce * Real.sqrt (absoluteError (L n) O)
      simpa only [pEq, sEq, r, T, S, J, W, f, PNat.mk_coe, CodingFamiliesSpec.primes,
        CodingSameSpec.RowChoice.mass, CodingSameSpec.ExtraWeight.eval, longMeasure,
        longCutoff, rowScale, scaleCutoff] using hh
    have hpoint (a) (v : T a) :
        (∫ x, rowGap (L n) O (rowScale a) (s v.val) (fun _ => 1) x ∂ρ n a v) ≤
        (∫ x, rowGap (L n) O (rowScale a) (s v.val) (W n a) x ∂ρ n a v) +
          R n + 2 * (E₀ n + J a v) := by
      let μ := longMeasure (P := P) a (L n).T
      let ρv := ρ n a v
      letI : IsProbabilityMeasure μ := P.probability _
      obtain ⟨h₁, h₃, hph, hU, hW, hbackground⟩ :=
        third_consistency (L n) O a hκ d v.val hdlen (hv a v) (hξ n a v)
      have herror := CodingRowError.error (L n) (rowScale a) (s v.val) O (C₁ : ℝ)
        (hds a v).1 (by exact_mod_cast (hds a v).2)
        (fun q hq => q.property.coprime_iff_not_dvd.mp (hc a (s v.val) (hr a v) q hq))
      have hremove := remove_weight_bound (L n) O a (s v.val) (F a) (hds a v).1 h₁ h₃ hph hU hW
      have hCP₁ := CodingSample.completion_projection h₁
      have hCP₃ := CodingSample.completion_projection h₃
      haveI : IsProbabilityMeasure ρv := ⟨calc
        ρv Set.univ = (ρv.map Prod.fst) Set.univ := by
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
        _ = 1 := by rw [h₁.map_eq]; exact measure_univ⟩
      haveI : IsProbabilityMeasure ρv.completion :=
        ⟨(Measure.completion_apply ρv Set.univ).trans measure_univ⟩
      have hshare (U : Set Ω) (hU : MeasurableSet[background P (length n) (s v.val)] U) :
          (Prod.fst ⁻¹' U) =ᵐ[ρv.completion] (Prod.snd ⁻¹' U) :=
        (measurePreserving_uncomplete ρv).quasiMeasurePreserving.ae (hbackground U hU)
      have hdev := hn a (s v.val) (hr a v) f none (by simp)
        (fun q hq => hF a v q (by simpa [supports, f, F, CodingFamiliesSpec.primes] using hq))
        ρv.completion Prod.fst Prod.snd hCP₁ hCP₃ hshare
      rw [samplingWeight_single] at hdev
      have hint := deviation_integrable (L n) O a (s v.val) (F a) (hds a v).1 h₁ h₃
      have hu := measurePreserving_uncomplete ρv
      let dev := fun x => deviation (L n) (rowScale a) (s v.val) (W n a) Prod.fst
        (decodedDifference (L n) O (rowScale a) (s v.val) Prod.fst Prod.snd) x
      let mapped := @Measure.map (NullMeasurableSpace (Ω × Ω) ρv) (Ω × Ω)
        inferInstance (mΩ.prod mΩ) id ρv.completion
      have hmeas : AEStronglyMeasurable dev mapped := by
        unfold mapped
        rw [hu.map_eq]
        exact hint.aestronglyMeasurable
      have hmap := integral_map hu.measurable.aemeasurable hmeas
      rw [hu.map_eq] at hmap
      have hdev' : (∫ x, deviation (L n) (rowScale a) (s v.val) (W n a) Prod.fst
          (decodedDifference (L n) O (rowScale a) (s v.val) Prod.fst Prod.snd) x ∂ρv) ≤ R n :=
        hmap.trans_le hdev
      refine hremove.trans ?_
      exact add_le_add (add_le_add le_rfl hdev')
        (mul_le_mul_of_nonneg_left (add_le_add herror le_rfl) (by norm_num))
    have hpointAvg (a : Table κ (length n).val) :
        testGap (L n) O a B A d (ρ n a) (fun _ => 1) ≤
          testGap (L n) O a B A d (ρ n a) (W n a) + R n + 2 * (E₀ n + S a) := by
      have hT := CodingTests.testPrimesNonempty B (scale a) (by have := hB.2; omega)
        (rowScale a).property A
      have hm := testMass_normalized hT
      unfold testGap S
      calc
        _ ≤ ∑ v : T a, ((T a).card : ℝ)⁻¹ *
          ((∫ x, rowGap (L n) O (rowScale a) (s v.val) (W n a) x ∂ρ n a v) +
            R n + 2 * (E₀ n + J a v)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpoint a v) (by positivity)
        _ = _ := sum_weighted_error _ _ _ _ _ hm
    refine (tableAverage_mono hpointAvg).trans ?_
    have hsplit : tableAverage (fun a => testGap (L n) O a B A d (ρ n a) (W n a) +
        R n + 2 * (E₀ n + S a)) = G n + R n + 2 * (E₀ n + tableAverage S) :=
      sum_weighted_error tableMass _ S _ _ hnrm
    rw [hsplit]
    linarith
  · have hRate : Tendsto R atTop (𝓝 0) := by
      simpa [R] using tendsto_const_nhds.mul
        ((CodingFamilySampling.rateTendsToZero κ hκ).comp hlength)
    have hE₀ : Tendsto E₀ atTop (𝓝 0) := by
      simpa [E₀] using tendsto_const_nhds.mul hL.2.2.2.2
    have hEW : Tendsto EW atTop (𝓝 0) := by
      simpa [EW] using tendsto_const_nhds.mul
        ((Real.continuous_sqrt.tendsto 0).comp hL.2.2.2.2)
    simpa using (hlim.add hRate).add (tendsto_const_nhds.mul (hE₀.add hEW))

end

end OrdinaryV89.CodingThird

universe v8_closure_c9da418a8593cba4_u0
theorem _root_.«OrdinaryV89».«CodingThird».«firstSecond» : _root_.«OrdinaryV89».«CodingThirdSpec».«firstSecondStatement».{v8_closure_c9da418a8593cba4_u0} :=
  @_root_.«OrdinaryV89».«CodingThird».«firstSecond_conditional».{v8_closure_c9da418a8593cba4_u0} (@_root_.«OrdinaryV89».«CodingLastWeight».«weightedFinal».{v8_closure_c9da418a8593cba4_u0})
theorem _root_.«OrdinaryV89».«CodingThird».«firstThird» : _root_.«OrdinaryV89».«CodingThirdSpec».«firstThirdStatement».{v8_closure_c9da418a8593cba4_u0} :=
  @_root_.«OrdinaryV89».«CodingThird».«firstThird_conditional».{v8_closure_c9da418a8593cba4_u0} (@_root_.«OrdinaryV89».«CodingLastWeight».«weightedFinal».{v8_closure_c9da418a8593cba4_u0})
theorem _root_.«OrdinaryV89».«CodingThird».«thirdCoupling» : _root_.«OrdinaryV89».«CodingThirdSpec».«thirdCouplingStatement».{v8_closure_c9da418a8593cba4_u0} :=
  @_root_.«OrdinaryV89».«CodingThird».«thirdCoupling_conditional».{v8_closure_c9da418a8593cba4_u0}
