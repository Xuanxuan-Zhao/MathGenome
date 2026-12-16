import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.GapContinuity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.RandomGrouping
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcCoupling
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PartitionApprox
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.UniformSpace.HeineCantor

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ShiftLimits

noncomputable section

open GapContinuitySpec ArcCouplingSpec

open private measurable_angularDistance_pair angularDistance_mem integrable_angularDistance
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcCoupling
open private groupingCost_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.RandomGrouping

private theorem probability_map_comp {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

private def sampleCoordinate {X : Type*} [MeasurableSpace X] {m : ℕ} [NeZero m]
    (P : ProbabilityMeasure X) : ProbabilityMeasure (X × Fin m) :=
  ⟨(P : Measure X).prod (uniformOn univ), inferInstance⟩

private theorem sampleCoordinate_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} [NeZero m] (P : ProbabilityMeasure X) {f : X → Y} (hf : Measurable f) :
    (sampleCoordinate (m := m) P).map (Prod.map f id) = sampleCoordinate (P.map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [sampleCoordinate, ProbabilityMeasure.toMeasure_map]
  change Measure.map (Prod.map f id) ((P : Measure X).prod (uniformOn (univ : Set (Fin m)))) =
    (Measure.map f (P : Measure X)).prod (uniformOn (univ : Set (Fin m)))
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]

private theorem sameClassEntropy {m : ℕ}
    {Γ Γ' : ProbabilityMeasure (CircleWord m × CircleWord m)}
    (h : Γ.map Prod.snd = Γ'.map Prod.snd) :
    groupingClassEntropy Γ = groupingClassEntropy Γ' := by
  have hmass (w : CircleWord m) :
      OrdinaryV89.ApEntropyDefsSpec.letterLaw (Γ : Measure (CircleWord m × CircleWord m)) Prod.snd w =
        OrdinaryV89.ApEntropyDefsSpec.letterLaw (Γ' : Measure (CircleWord m × CircleWord m)) Prod.snd w := by
    have he := congrArg (fun P : ProbabilityMeasure (CircleWord m) =>
      (P : Measure _).real {w}) h
    simpa only [OrdinaryV89.ApEntropyDefsSpec.letterLaw, measureReal_def,
      ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable (measurableSet_singleton w)]
      using he
  simp only [groupingClassEntropy, GroupingSpec.groupingClassEntropy,
    OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal, OrdinaryV89.ApEntropyDefsSpec.letterEntropy]
  rw [funext hmass]

private theorem groupingInfimum_transfer {m : ℕ} [NeZero m]
    (α coefficient : ℝ) (hα : ArcSpec.IsArcLength α) (hc : 1 < coefficient)
    (P : ProbabilityMeasure (CircleWord m × CircleWord m)) (hδ : meanAngularDistance P < 1 / 4) :
    groupingInfimum α coefficient (P.map Prod.snd) ≤
      groupingInfimum α coefficient (P.map Prod.fst) +
        (m : ℝ) * EntropySpec.binaryEntropy (2 * meanAngularDistance P) := by
  classical
  let W := P.map Prod.fst
  let W' := P.map Prod.snd
  let k := (m : ℝ) * EntropySpec.binaryEntropy (2 * meanAngularDistance P)
  let cost (Γ : RandomizedGrouping W') := groupingCost α coefficient Γ.val
  have hbdd : BddBelow (range cost) :=
    ⟨0, fun _ ⟨Γ, hΓ⟩ => hΓ ▸ groupingCost_nonneg (by linarith) Γ.val⟩
  let c₀ : WordGrouping m := ⟨fun _ => 1, measurable_const, by simp⟩
  let : Nonempty (WordGrouping m) := ⟨c₀⟩
  suffices h : groupingInfimum α coefficient W' - k ≤ groupingInfimum α coefficient W by
    exact sub_le_iff_le_add.mp h
  apply le_ciInf
  intro c
  let A (p : CircleWord m × CircleWord m) := c.val p.1
  have hA : Measurable A := c.property.1.comp measurable_fst
  let G (p : CircleWord m × CircleWord m) := (p.1, A p)
  let G' (p : CircleWord m × CircleWord m) := (p.2, A p)
  have hG : Measurable G := measurable_fst.prodMk hA
  have hG' : Measurable G' := measurable_snd.prodMk hA
  let Γ := groupingJointLaw W c
  let Γ' := P.map G'
  have hΓ : Γ = P.map G := probability_map_comp P measurable_fst
    (measurable_id.prodMk c.property.1)
  have hclass : Γ.map Prod.snd = Γ'.map Prod.snd := by
    rw [hΓ, probability_map_comp P hG measurable_snd]
    exact (probability_map_comp P hG' measurable_snd).symm
  have hΓ'adm : Γ'.map Prod.fst = W' ∧
      ∃ s : Set (CircleWord m), s.Finite ∧ (Γ'.map Prod.snd : Measure _) s = 1 := by
    refine ⟨probability_map_comp P hG' measurable_fst, ?_⟩
    rw [← hclass]
    exact (groupingJointLaw_admissible W c).2
  let r : RandomizedGrouping W' := ⟨Γ', hΓ'adm⟩
  have hinf : groupingInfimum α coefficient W' ≤ groupingCost α coefficient Γ' := by
    change GroupingSpec.groupingInfimum α coefficient W' ≤ _
    rw [← randomizedGroupingInfimum_eq α coefficient hα hc W']
    exact ciInf_le hbdd r
  let Q : ProbabilityMeasure ((CircleWord m × CircleWord m) × Fin m) := sampleCoordinate P
  let X (p : (CircleWord m × CircleWord m) × Fin m) := p.1.1 p.2
  let Y (p : (CircleWord m × CircleWord m) × Fin m) := p.1.2 p.2
  let R (p : (CircleWord m × CircleWord m) × Fin m) := (A p.1 p.2)⁻¹
  have hX : Measurable X := measurable_from_prod_countable_left fun i =>
    (measurable_pi_apply i).comp measurable_fst
  have hY : Measurable Y := measurable_from_prod_countable_left fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hR : Measurable R := measurable_from_prod_countable_left fun i =>
    ((measurable_pi_apply i).comp hA).inv
  let B (p : (CircleWord m × CircleWord m) × Fin m) := (X p, Y p, R p)
  have hB : Measurable B := hX.prodMk (hY.prodMk hR)
  have hd : ∫ p, angularDistance p.1 p.2.1 ∂(↑(Q.map B) : Measure (Circle × Circle × Circle)) =
      meanAngularDistance P := by
    have hf : Measurable (fun p : Circle × Circle × Circle => angularDistance p.1 p.2.1) :=
      measurable_angularDistance_pair measurable_fst (measurable_fst.comp measurable_snd)
    rw [ProbabilityMeasure.toMeasure_map, integral_map hB.aemeasurable hf.aestronglyMeasurable]
    change ∫ p, angularDistance (X p) (Y p) ∂((P : Measure _).prod (uniformOn univ)) = _
    rw [integral_prod_symm _ (integrable_angularDistance hX hY)]
    unfold meanAngularDistance
    rw [uniformOn, ProbabilityTheory.cond, Measure.restrict_univ, integral_smul_measure, integral_count,
      Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp [ENNReal.toReal_inv, div_eq_inv_mul, X, Y]
  have hrot := arcEntropySharedRotationCoupling α hα (Q.map B) (by rwa [hd])
  change |arcEntropy α ((Q.map B).map (fun p => p.1 * p.2.2)) -
    arcEntropy α ((Q.map B).map (fun p => p.2.1 * p.2.2))| ≤
    EntropySpec.binaryEntropy (2 * (∫ p, angularDistance p.1 p.2.1 ∂(↑(Q.map B) : Measure (Circle × Circle × Circle)))) at hrot
  let res (p : (CircleWord m × CircleWord m) × Fin m) := p.1.1 p.2 * (p.1.2 p.2)⁻¹
  have hres : Measurable res := measurable_groupingResidual m
  have hres₁ : (Q.map B).map (fun p => p.1 * p.2.2) = pooledResidual Γ := by
    have hf : Measurable (fun p : Circle × Circle × Circle => p.1 * p.2.2) := by fun_prop
    rw [hΓ, probability_map_comp Q hB hf]
    change Q.map (res ∘ Prod.map G id) = (sampleCoordinate (P.map G)).map res
    have hp : Measurable (Prod.map G (id : Fin m → Fin m)) :=
      (hG.comp measurable_fst).prodMk measurable_snd
    rw [← sampleCoordinate_map P hG]
    exact (probability_map_comp Q hp hres).symm
  have hres₂ : (Q.map B).map (fun p => p.2.1 * p.2.2) = pooledResidual Γ' := by
    have hf : Measurable (fun p : Circle × Circle × Circle => p.2.1 * p.2.2) := by fun_prop
    rw [probability_map_comp Q hB hf]
    change Q.map (res ∘ Prod.map G' id) = (sampleCoordinate (P.map G')).map res
    have hp : Measurable (Prod.map G' (id : Fin m → Fin m)) :=
      (hG'.comp measurable_fst).prodMk measurable_snd
    rw [← sampleCoordinate_map P hG']
    exact (probability_map_comp Q hp hres).symm
  rw [hres₁, hres₂, hd, abs_sub_comm] at hrot
  have hcost : groupingCost α coefficient Γ' ≤ groupingCost α coefficient Γ + k := by
    change coefficient * groupingClassEntropy Γ' + (m : ℝ) * arcEntropy α (pooledResidual Γ') ≤
      coefficient * groupingClassEntropy Γ + (m : ℝ) * arcEntropy α (pooledResidual Γ) + k
    rw [← sameClassEntropy hclass]
    have hmul := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hrot)
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    dsimp [k]
    linarith
  exact sub_le_iff_le_add.mpr (hinf.trans hcost)

private theorem meanAngularDistance_swap {m : ℕ}
    (P : ProbabilityMeasure (CircleWord m × CircleWord m)) :
    meanAngularDistance (P.map Prod.swap) = meanAngularDistance P := by
  unfold meanAngularDistance
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_swap.aemeasurable
    (measurable_angularDistance_pair ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change ArcSpec.angularDistance (p.2 i) (p.1 i) = ArcSpec.angularDistance (p.1 i) (p.2 i)
    simp only [ArcSpec.angularDistance, ← inv_div (p.1 i) (p.2 i), Circle.coe_inv,
      Complex.abs_arg_inv]

theorem groupingInfimumCoupling : groupingInfimumCouplingStatement := by
  intro m hm α coefficient hα hc P hδ
  have h₁ := groupingInfimum_transfer α coefficient hα hc P hδ
  have h₂ := groupingInfimum_transfer α coefficient hα hc (P.map Prod.swap)
    (by rwa [meanAngularDistance_swap])
  rw [meanAngularDistance_swap, probability_map_comp P measurable_swap measurable_fst,
    probability_map_comp P measurable_swap measurable_snd] at h₂
  change groupingInfimum α coefficient (P.map Prod.fst) ≤
    groupingInfimum α coefficient (P.map Prod.snd) + _ at h₂
  change |groupingInfimum α coefficient (P.map Prod.fst) -
    groupingInfimum α coefficient (P.map Prod.snd)| ≤ _
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Product coupling of finite measures with equal total mass, including mass zero. -/
private def coupleFinite {K : Type*} [MeasurableSpace K] (μ ν : Measure K) :
    Measure (K × K) :=
  (μ univ)⁻¹ • μ.prod ν

private theorem coupleFinite_marginals {K : Type*} [MeasurableSpace K]
    (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ univ = ν univ) :
    (coupleFinite μ ν).map Prod.fst = μ ∧ (coupleFinite μ ν).map Prod.snd = ν := by
  by_cases hz : μ univ = 0
  · have hμ := Measure.measure_univ_eq_zero.mp hz
    have hν := Measure.measure_univ_eq_zero.mp (h.symm.trans hz)
    simp [hμ, hν, coupleFinite]
  have hcancel : (μ univ)⁻¹ * μ univ = 1 :=
    ENNReal.inv_mul_cancel hz (measure_ne_top μ univ)
  constructor
  · rw [coupleFinite, Measure.map_smul, Measure.map_fst_prod, ← h, smul_smul, hcancel, one_smul]
    exact measurable_fst.aemeasurable
  · rw [coupleFinite, Measure.map_smul, Measure.map_snd_prod, smul_smul, hcancel, one_smul]
    exact measurable_snd.aemeasurable

private def takeMass {K : Type*} [MeasurableSpace K] (μ : Measure K)
    (s : Set K) (a : ℝ≥0∞) : Measure K :=
  ((μ s)⁻¹ * a) • μ.restrict s

private theorem takeMass_le {K : Type*} [MeasurableSpace K] (μ : Measure K)
    {s : Set K} {a : ℝ≥0∞} (ha : a ≤ μ s) : takeMass μ s a ≤ μ.restrict s := by
  have hcoeff : (μ s)⁻¹ * a ≤ 1 :=
    (mul_le_mul_right ha _).trans (ENNReal.inv_mul_le_one _)
  apply Measure.le_iff.mpr
  intro t _
  rw [takeMass, Measure.smul_apply, smul_eq_mul]
  simpa using mul_le_mul_left hcoeff (μ.restrict s t)

private theorem takeMass_univ {K : Type*} [MeasurableSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] {s : Set K} {a : ℝ≥0∞} (ha : a ≤ μ s) :
    takeMass μ s a univ = a := by
  by_cases hz : μ s = 0
  · have : a = 0 := le_antisymm (ha.trans_eq hz) bot_le
    simp [takeMass, this]
  rw [takeMass, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    mul_right_comm, ENNReal.inv_mul_cancel hz (measure_ne_top μ s), one_mul]

private theorem couple_partition {K : Type*} [MeasurableSpace K] {n : ℕ}
    (μ ν : ProbabilityMeasure K) (q : K → Fin n) (hq : Measurable q) :
    ∃ P : ProbabilityMeasure (K × K), P.map Prod.fst = μ ∧ P.map Prod.snd = ν ∧
      (P : Measure (K × K)) {p | q p.1 ≠ q p.2} ≤
        1 - ∑ i : Fin n, min ((μ : Measure K) (q ⁻¹' {i})) ((ν : Measure K) (q ⁻¹' {i})) := by
  classical
  let s (i : Fin n) : Set K := q ⁻¹' {i}
  have hs (i : Fin n) : MeasurableSet (s i) := hq (measurableSet_singleton i)
  have hcover : ⋃ i, s i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨q x, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij ?_
    exact (show q x = i from hi).symm.trans (show q x = j from hj)
  let a (i : Fin n) := min ((μ : Measure K) (s i)) ((ν : Measure K) (s i))
  let L (i : Fin n) := takeMass (μ : Measure K) (s i) (a i)
  let R (i : Fin n) := takeMass (ν : Measure K) (s i) (a i)
  have hL (i : Fin n) : L i ≤ (μ : Measure K).restrict (s i) := takeMass_le _ (min_le_left ..)
  have hR (i : Fin n) : R i ≤ (ν : Measure K).restrict (s i) := takeMass_le _ (min_le_right ..)
  have hLm (i : Fin n) : L i univ = a i := takeMass_univ _ (min_le_left ..)
  have hRm (i : Fin n) : R i univ = a i := takeMass_univ _ (min_le_right ..)
  have sumRestrict (ρ : Measure K) : ∑ i, ρ.restrict (s i) = ρ := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hdisj hs, hcover, Measure.restrict_univ]
  have hsumL : (∑ i, L i) ≤ (μ : Measure K) :=
    (Finset.sum_le_sum fun i _ => hL i).trans_eq (sumRestrict μ)
  have hsumR : (∑ i, R i) ≤ (ν : Measure K) :=
    (Finset.sum_le_sum fun i _ => hR i).trans_eq (sumRestrict ν)
  let : IsFiniteMeasure (∑ i, L i) := isFiniteMeasure_of_le _ hsumL
  let : IsFiniteMeasure (∑ i, R i) := isFiniteMeasure_of_le _ hsumR
  let l := (μ : Measure K) - ∑ i, L i
  let r := (ν : Measure K) - ∑ i, R i
  have hl : l univ = 1 - ∑ i, a i := by
    rw [Measure.sub_apply MeasurableSet.univ hsumL, measure_univ, Measure.finsetSum_apply]
    simp only [hLm]
  have hr : r univ = 1 - ∑ i, a i := by
    rw [Measure.sub_apply MeasurableSet.univ hsumR, measure_univ, Measure.finsetSum_apply]
    simp only [hRm]
  let (i : Fin n) : IsFiniteMeasure (L i) :=
    isFiniteMeasure_of_le _ ((hL i).trans Measure.restrict_le_self)
  let (i : Fin n) : IsFiniteMeasure (R i) :=
    isFiniteMeasure_of_le _ ((hR i).trans Measure.restrict_le_self)
  let : IsFiniteMeasure l := isFiniteMeasure_of_le _ Measure.sub_le
  let : IsFiniteMeasure r := isFiniteMeasure_of_le _ Measure.sub_le
  let J (i : Fin n) := coupleFinite (L i) (R i)
  let M := coupleFinite l r
  have hJ (i : Fin n) : (J i).map Prod.fst = L i ∧ (J i).map Prod.snd = R i :=
    coupleFinite_marginals _ _ ((hLm i).trans (hRm i).symm)
  have hM : M.map Prod.fst = l ∧ M.map Prod.snd = r :=
    coupleFinite_marginals _ _ (hl.trans hr.symm)
  let π := M + ∑ i, J i
  have mapsum {f : K × K → K} (hf : Measurable f) :
      (∑ i, J i).map f = ∑ i, (J i).map f := by
    ext t ht
    simp only [Measure.map_apply hf ht, Measure.finsetSum_apply]
  have hfst : π.map Prod.fst = (μ : Measure K) := by
    rw [Measure.map_add _ _ measurable_fst, hM.1, mapsum measurable_fst]
    simp only [fun i => (hJ i).1]
    exact Measure.sub_add_cancel_of_le hsumL
  have hsnd : π.map Prod.snd = (ν : Measure K) := by
    rw [Measure.map_add _ _ measurable_snd, hM.2, mapsum measurable_snd]
    simp only [fun i => (hJ i).2]
    exact Measure.sub_add_cancel_of_le hsumR
  let P : ProbabilityMeasure (K × K) := ⟨π, ⟨by
    have := congrArg (fun ρ : Measure K => ρ univ) hfst
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this⟩⟩
  refine ⟨P, ProbabilityMeasure.toMeasure_injective hfst,
    ProbabilityMeasure.toMeasure_injective hsnd, ?_⟩
  let bad : Set (K × K) := {p | q p.1 ≠ q p.2}
  have hbad : MeasurableSet bad :=
    (measurableSet_eq_fun (hq.comp measurable_fst) (hq.comp measurable_snd)).compl
  have hJbad (i : Fin n) : J i bad = 0 := by
    have hf : J i (Prod.fst ⁻¹' (s i)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst (hs i).compl, (hJ i).1]
      refine le_antisymm ((hL i) _ |>.trans_eq ?_) bot_le
      rw [Measure.restrict_apply (hs i).compl, compl_inter_self, measure_empty]
    have hg : J i (Prod.snd ⁻¹' (s i)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd (hs i).compl, (hJ i).2]
      refine le_antisymm ((hR i) _ |>.trans_eq ?_) bot_le
      rw [Measure.restrict_apply (hs i).compl, compl_inter_self, measure_empty]
    refine measure_mono_null (t := Prod.fst ⁻¹' (s i)ᶜ ∪ Prod.snd ⁻¹' (s i)ᶜ) ?_ ?_
    · intro p hp
      by_contra hn
      have h₁ : q p.1 = i := by
        by_contra hne
        exact hn (Or.inl hne)
      have h₂ : q p.2 = i := by
        by_contra hne
        exact hn (Or.inr hne)
      exact hp (h₁.trans h₂.symm)
    · exact measure_union_null_iff.mpr ⟨hf, hg⟩
  have hMuniv : M univ = l univ := by
    rw [← hM.1, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  change (M + ∑ i, J i) bad ≤ _
  rw [Measure.add_apply, Measure.finsetSum_apply]
  simp only [hJbad, Finset.sum_const_zero, add_zero]
  exact (measure_mono (subset_univ _)).trans (hMuniv.trans hl).le

private theorem continuous_angularDistance :
    Continuous (fun p : Circle × Circle => angularDistance p.1 p.2) := by
  let F (p : Circle × Circle) : Circle := p.1 / p.2
  have hF : Continuous F := continuous_fst.div' continuous_snd
  have heq (z : Circle) : |Complex.arg (z : ℂ)| = Real.arccos (z : ℂ).re := by
    symm
    apply Real.arccos_eq_of_eq_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)
    rw [Real.cos_abs, Complex.cos_arg z.coe_ne_zero, Circle.norm_coe, div_one]
  change Continuous (fun p => |Complex.arg (F p : ℂ)| / (2 * Real.pi))
  simp only [heq]
  exact (Real.continuous_arccos.comp (Complex.continuous_re.comp
    (continuous_subtype_val.comp hF))).div_const _

private theorem angularDistance_lt_of_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z w : Circle, dist z w < η → angularDistance z w < ε := by
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous continuous_angularDistance) ε hε
  refine ⟨η, hη, fun z w hzw => ?_⟩
  have hb := h (a := (z, w)) (b := (z, z)) (by simpa [Prod.dist_eq, dist_comm] using hzw)
  have hz : angularDistance z z = 0 := by simp [angularDistance, ArcSpec.angularDistance]
  rw [Real.dist_eq, hz, sub_zero, abs_of_nonneg (angularDistance_mem z w).1] at hb
  exact hb

private theorem partitionMass {K : Type*} [MeasurableSpace K] {n : ℕ}
    (W : ProbabilityMeasure K) (q : K → Fin n) (hq : Measurable q) :
    ∑ i : Fin n, (W : Measure K) (q ⁻¹' {i}) = 1 := by
  let s (i : Fin n) : Set K := q ⁻¹' {i}
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij
      ((show q x = i from hi).symm.trans (show q x = j from hj))
  have hs (i : Fin n) : MeasurableSet (s i) := hq (measurableSet_singleton i)
  have hcover : ⋃ i, s i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨q x, rfl⟩
  calc
    ∑ i, (W : Measure K) (s i) = ∑' i, (W : Measure K) (s i) := (tsum_fintype _).symm
    _ = (W : Measure K) (⋃ i, s i) := (measure_iUnion hd hs).symm
    _ = 1 := by rw [hcover, measure_univ]

theorem eventuallyAngularCoupling : eventuallyAngularCouplingStatement := by
  classical
  intro m hm W ε hε
  obtain ⟨η, hη, hang⟩ := angularDistance_lt_of_dist_lt (show 0 < ε / 2 by positivity)
  obtain ⟨n, q, hq, hnull, hmesh⟩ := fineNullPartition W hη
  let A (V : ProbabilityMeasure (CircleWord m)) :=
    ∑ i : Fin n, min ((W : Measure (CircleWord m)) (q ⁻¹' {i}))
      ((V : Measure (CircleWord m)) (q ⁻¹' {i}))
  have hmass : Tendsto A (𝓝 W) (𝓝 1) := by
    unfold A
    rw [← partitionMass W q hq]
    apply tendsto_finsetSum
    intro i _
    let s := q ⁻¹' {i}
    have ht : Tendsto (fun V : ProbabilityMeasure (CircleWord m) => (V : Measure _) s)
        (𝓝 W) (𝓝 ((W : Measure _) s)) :=
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tendsto_id (hnull i)
    have hconst : Tendsto (fun _ : ProbabilityMeasure (CircleWord m) => (W : Measure _) s)
        (𝓝 W) (𝓝 ((W : Measure _) s)) := tendsto_const_nhds
    simpa only [min_self] using hconst.min ht
  have hreal : Tendsto (fun V => (A V).toReal) (𝓝 W) (𝓝 1) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hmass
    rw [ENNReal.toReal_one] at ht
    exact ht
  filter_upwards [hreal.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))] with V hV
  obtain ⟨P, hfst, hsnd, hbad⟩ := couple_partition W V q hq
  refine ⟨P, hfst, hsnd, ?_⟩
  let bad : Set (CircleWord m × CircleWord m) := {p | q p.1 ≠ q p.2}
  have hbadm : MeasurableSet bad :=
    (measurableSet_eq_fun (hq.comp measurable_fst) (hq.comp measurable_snd)).compl
  have hAle : A V ≤ 1 := by
    rw [← partitionMass W q hq]
    exact Finset.sum_le_sum fun i _ => min_le_left ..
  have hbadreal : (P : Measure (CircleWord m × CircleWord m)).real bad < ε := by
    have htt := ENNReal.toReal_mono (show 1 - A V ≠ ∞ by
      exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hbad
    rw [ENNReal.toReal_sub_of_le hAle ENNReal.one_ne_top, ENNReal.toReal_one] at htt
    exact htt.trans_lt (by linarith)
  have hcoord (i : Fin m) :
      ∫ p, angularDistance (p.1 i) (p.2 i) ∂(P : Measure (CircleWord m × CircleWord m)) <
        ε := by
    have hI : Integrable (bad.indicator (fun _ => (1 / 2 : ℝ)))
        (P : Measure (CircleWord m × CircleWord m)) := (integrable_const _).indicator hbadm
    calc
      _ ≤ ∫ p, ε / 2 + bad.indicator (fun _ => (1 / 2 : ℝ)) p
          ∂(P : Measure (CircleWord m × CircleWord m)) := by
        refine integral_mono (integrable_angularDistance
          ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply i).comp measurable_snd))
          ((integrable_const _).add hI) fun p => ?_
        by_cases hp : q p.1 = q p.2
        · rw [indicator_of_notMem (show p ∉ bad from not_not.mpr hp), add_zero]
          exact (hang _ _ ((dist_pi_lt_iff hη).mp (hmesh _ _ hp) i)).le
        · rw [indicator_of_mem (show p ∈ bad from hp)]
          exact (angularDistance_mem _ _).2.trans (by linarith)
      _ < ε := by
        rw [integral_add (integrable_const _) hI, integral_const, integral_indicator_const _ hbadm,
          smul_eq_mul, smul_eq_mul]
        have hone : (P : Measure (CircleWord m × CircleWord m)).real univ = 1 := by
          simp [measureReal_def]
        rw [hone, one_mul]
        linarith
  unfold meanAngularDistance
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [div_lt_iff₀ hmpos]
  calc
    _ < ∑ _i : Fin m, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => hcoord i)
    _ = ε * (m : ℝ) := by simp [mul_comm]

theorem continuousGroupingGap : continuousGroupingGapStatement := by
  intro m hm α coefficient hα hc
  have hcont : Continuous (groupingInfimum (m := m) α coefficient) := by
    apply continuous_iff_continuousAt.mpr
    intro W
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let f (δ : ℝ) := (m : ℝ) * EntropySpec.binaryEntropy (2 * δ)
    have hf : Continuous f :=
      continuous_const.mul (continuous_binaryEntropy.comp (continuous_const.mul continuous_id))
    have hzero : f 0 = 0 := by simp [f, EntropySpec.binaryEntropy, Real.negMulLog]
    have hlim : Tendsto f (𝓝 0) (𝓝 0) := by
      have ht : Tendsto f (𝓝 0) (𝓝 (f 0)) := hf.continuousAt
      rwa [hzero] at ht
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hlim (Iio_mem_nhds hε))
    filter_upwards [eventuallyAngularCoupling W (lt_min hr (by norm_num : 0 < (1 : ℝ) / 4))]
      with V hV
    obtain ⟨P, hp, hq, hd⟩ := hV
    have hnonneg : 0 ≤ meanAngularDistance P := by
      unfold meanAngularDistance
      exact div_nonneg (Finset.sum_nonneg fun i _ =>
        integral_nonneg fun _ => (angularDistance_mem _ _).1) (Nat.cast_nonneg _)
    have hbound := groupingInfimumCoupling α coefficient hα hc P
      (hd.trans_le (min_le_right _ _))
    rw [hp, hq] at hbound
    rw [Real.dist_eq, abs_sub_comm]
    exact hbound.trans_lt (hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      exact hd.trans_le (min_le_left _ _)))
  exact hcont.sub (continuous_arc_word_entropy α hα m)

end
end ShiftLimits
