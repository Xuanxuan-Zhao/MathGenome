import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.DuplicatedGap
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.DuplicatedSigns
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.Grouping
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcConcavity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.EntropyEquality
import Mathlib.Probability.ConditionalProbability
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace ShiftLimits.DuplicatedGap
local notation "F" => ArcSpec.arcEntropy

open DuplicatedGapSpec DuplicatedSigns EntropySpec ArcSpec
open OrdinaryV89.ApEntropyDefsSpec
open private bits_indep eval_mass sample_measure entropy_fair sign_injective
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.DuplicatedSigns
open private conditionalMutualInformation_as_entropies mutualInformation_eq_conditional_bot from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.EntropyEquality
open private entropy_map from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate

noncomputable section

local notation "P" => (sampleLaw : Measure DuplicatedGapSpec.Sample)
local notation "Q" => (iid fairBit : Measure (Path Bool))
local notation "letterEntropyBits" => EntropySpec.letterEntropyBits
local notation "conditionalEntropyGivenBits" => EntropySpec.conditionalEntropyGivenBits
local notation "mutualInformationBits" => EntropySpec.mutualInformationBits
local notation "conditionalMutualInformationGivenBits" => EntropySpec.conditionalMutualInformationGivenBits
local notation "groupingClassEntropy" => GroupingSpec.groupingClassEntropy
local notation "groupingJointLaw" => GroupingSpec.groupingJointLaw
local notation "groupingInfimum" => GroupingSpec.groupingInfimum
local notation "pooledResidual" => GroupingSpec.pooledResidual
local notation "groupingGap" => GroupingSpec.groupingGap

private theorem measurable_site {m : ℕ} (i : Fin m) : Measurable (site i) := by
  have h (o : Bool) : Measurable (fun p : DuplicatedGapSpec.Sample => p.2 (pairIndex o (i : ℕ))) :=
    (measurable_pi_apply _).comp measurable_snd
  have he : site i = fun p => if p.1 = true then p.2 (pairIndex true (i : ℕ))
      else p.2 (pairIndex false (i : ℕ)) := by
    funext p
    rcases p with ⟨o, x⟩
    cases o <;> rfl
  rw [he]
  exact (h true).ite (measurable_fst (measurableSet_singleton true)) (h false)

private theorem measurable_assigned {m : ℕ} (c : WordGrouping m) : Measurable (assigned c) :=
  c.property.1.comp ((measurable_word m).comp measurable_samplePath)

private theorem measurable_classLabel {m : ℕ} (c : WordGrouping m) :
    Measurable (classLabel c) := (measurable_assigned c).subtype_mk

private theorem measurable_phaseLabel {m : ℕ} (c : WordGrouping m) (i : Fin m) :
    Measurable (phaseLabel c i) := ((measurable_pi_apply i).comp (measurable_assigned c)).subtype_mk

private def labelToPhase {m : ℕ} (c : WordGrouping m) (i : Fin m) (a : Class c) : Phase c i :=
  ⟨a.val i, by obtain ⟨w, hw⟩ := a.property; exact ⟨w, congrFun hw i⟩⟩

private theorem offset_mass (o : Bool) :
    P (Prod.fst ⁻¹' {o}) = 1 / 2 := by
  rw [sample_measure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (f := Prod.mk _) (measurable_const.prodMk measurable_id)
      (measurable_fst (measurableSet_singleton o)),
    Measure.map_apply (f := Prod.mk _) (measurable_const.prodMk measurable_id)
      (measurable_fst (measurableSet_singleton o))]
  cases o <;> simp [smul_eq_mul, Set.preimage]

private theorem cond_offset (o : Bool) :
    P[|Prod.fst ← o] = (Q).map (Prod.mk o) := by
  ext s hs
  have he (a : Bool) : Measurable (Prod.mk a : Path Bool → DuplicatedGapSpec.Sample) :=
    measurable_const.prodMk measurable_id
  rw [ProbabilityTheory.cond_apply' hs, offset_mass, sample_measure, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply, Measure.map_apply (he false),
    Measure.map_apply (he true), Measure.map_apply (he o)]
  · cases o <;> simp [Set.preimage, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
  all_goals first | exact hs | exact (measurable_fst (measurableSet_singleton o)).inter hs

/-- Conditioning on a finite label averages the letter entropies of its normalized fibres. -/
private theorem condEntropy_fibres {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → A} {g : Ω → B}
    (hf : Measurable f) (hg : Measurable g) :
    conditionalEntropyGivenBits μ f g =
      ∑ a, (μ (g ⁻¹' {a})).toReal * letterEntropyBits (μ[|g ← a]) f := by
  rw [conditionalEntropyGivenFibres μ hf hg]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  unfold EntropySpec.letterEntropyBits EntropySpec.entropyBits letterEntropyReal letterEntropy
  congr 2
  funext u
  rw [letterLaw, ProbabilityTheory.cond_apply' (hf (measurableSet_singleton u)),
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

private theorem offset_entropy {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite A] {f : DuplicatedGapSpec.Sample → A} (hf : Measurable f) :
    conditionalEntropyGivenBits P f Prod.fst =
      ∑ o : Bool, (1 / 2 : ℝ) * letterEntropyBits Q (f ∘ Prod.mk o) := by
  rw [condEntropy_fibres P hf measurable_fst]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [cond_offset, offset_mass, entropy_map Q (f := Prod.mk o) (measurable_const.prodMk measurable_id) hf]
  norm_num

private theorem siteLaw {m : ℕ} (i : Fin m) : (P).map (site i) = (fairBit : Measure Bool) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_site i) (measurableSet_singleton a), sample_measure,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  have h (o : Bool) : ((Q).map (Prod.mk o)) (site i ⁻¹' {a}) = 1 / 2 := by
    rw [Measure.map_apply (f := Prod.mk _) (measurable_const.prodMk measurable_id)
      (measurable_site i (measurableSet_singleton a))]
    exact eval_mass (pairIndex o (i : ℕ)) a
  rw [h, h]
  have hm : (fairBit : Measure Bool) {a} = 1 / 2 := by
    rw [← eval_mass 0 a, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton a)]
    exact (congrArg (fun μ : ProbabilityMeasure Bool => (μ : Measure Bool) {a}) (marginal_iid fairBit 0)).symm
  rw [hm]
  simp only [smul_eq_mul, one_div, ← two_mul, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem site_entropy {m : ℕ} (i : Fin m) : letterEntropyBits P (site i) = 1 := by
  change letterEntropyBits P (id ∘ site i) = 1
  rw [← entropy_map P (measurable_site i) measurable_id, siteLaw, entropy_fair]

private theorem site_condEntropy {m : ℕ} (i : Fin m) :
    conditionalEntropyGivenBits P (site i) Prod.fst = 1 := by
  rw [offset_entropy (measurable_site i)]
  have h (o : Bool) : letterEntropyBits Q (site i ∘ Prod.mk o) = 1 := by
    change letterEntropyBits Q (id ∘ fun x => x (pairIndex o (i : ℕ))) = 1
    rw [← entropy_map Q (measurable_pi_apply _) measurable_id]
    change letterEntropyBits ((marginal (pairIndex o (i : ℕ)) (iid fairBit) : ProbabilityMeasure Bool) :
      Measure Bool) id = 1
    rw [marginal_iid, entropy_fair]
  simp [h]

private theorem offset_information {A B : Type*}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    {f : DuplicatedGapSpec.Sample → A} {g : DuplicatedGapSpec.Sample → B}
    (hf : Measurable f) (hg : Measurable g) :
    conditionalMutualInformationGivenBits P f g Prod.fst =
      ∑ o : Bool, (1 / 2 : ℝ) * mutualInformationBits Q (f ∘ Prod.mk o) (g ∘ Prod.mk o) := by
  unfold EntropySpec.conditionalMutualInformationGivenBits
  rw [conditionalMutualInformation_as_entropies P measurable_fst.comap_le hf hg]
  change conditionalEntropyGivenBits P f Prod.fst + conditionalEntropyGivenBits P g Prod.fst -
    conditionalEntropyGivenBits P (fun x => (f x, g x)) Prod.fst = _
  rw [offset_entropy hf, offset_entropy hg, offset_entropy (hf.prodMk hg),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← mul_add, ← mul_sub]
  congr 1
  have h : Measurable (Prod.mk o : Path Bool → DuplicatedGapSpec.Sample) :=
    measurable_const.prodMk measurable_id
  rw [mutualInformation_eq_conditional_bot Q (hf.comp h),
    conditionalMutualInformation_as_entropies Q bot_le (hf.comp h) (hg.comp h),
    conditionalEntropyBot Q (hf.comp h), conditionalEntropyBot Q (hg.comp h),
    conditionalEntropyBot Q ((hf.comp h).prodMk (hg.comp h))]
  rfl

private def wordSample (m : ℕ) : DuplicatedGapSpec.Sample → CircleWord m :=
  ProcessSpec.word m ∘ samplePath

private theorem measurable_wordSample (m : ℕ) : Measurable (wordSample m) :=
  (measurable_word m).comp measurable_samplePath

private theorem wordSample_law (m : ℕ) :
    sampleLaw.map (wordSample m) = ProcessSpec.wordLaw m law := by
  apply Subtype.ext
  change (P).map (wordSample m) = ((P).map samplePath).map (ProcessSpec.word m)
  rw [Measure.map_map (measurable_word m) measurable_samplePath]
  rfl

private theorem joint_law {m : ℕ} (c : WordGrouping m) :
    (groupingJointLaw (ProcessSpec.wordLaw m law) c : Measure _) =
      (P).map (fun p => (wordSample m p, assigned c p)) := by
  rw [← wordSample_law]
  exact Measure.map_map (measurable_id.prodMk c.property.1) (measurable_wordSample m)

private theorem class_entropy {m : ℕ} (c : WordGrouping m) :
    groupingClassEntropy (groupingJointLaw (ProcessSpec.wordLaw m law) c) =
      letterEntropyBits P (classLabel c) := by
  classical
  unfold GroupingSpec.groupingClassEntropy EntropySpec.letterEntropyBits
    letterEntropyReal letterEntropy entropy
  rw [joint_law]
  congr 2
  rw [← tsum_subtype_eq_of_support_subset (s := range c.val)]
  · apply tsum_congr
    intro a
    congr 2
    unfold letterLaw
    rw [Measure.map_apply ((measurable_wordSample m).prodMk (measurable_assigned c))
      (measurable_snd (measurableSet_singleton a.val))]
    congr 2
    ext p
    change assigned c p = a.val ↔ classLabel c p = a
    change (classLabel c p).val = a.val ↔ classLabel c p = a
    exact Subtype.ext_iff.symm
  · intro a ha
    by_contra hn
    have he : (fun p => (wordSample m p, assigned c p)) ⁻¹' (Prod.snd ⁻¹' {a}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hn ⟨wordSample m p, hp⟩
    apply ha
    change ENNReal.ofReal (Real.negMulLog (letterLaw _ Prod.snd a)) = 0
    rw [letterLaw, Measure.map_apply ((measurable_wordSample m).prodMk (measurable_assigned c))
      (measurable_snd (measurableSet_singleton a)), he]
    simp

private def pairGroup {m : ℕ} (o : Bool) (i : Fin m) : Fin (m + 1) :=
  ⟨(i.val + if o then 1 else 0) / 2, by
    have := i.isLt
    cases o <;> simp <;> omega⟩

private theorem pairGroup_int {m : ℕ} (o : Bool) (i : Fin m) :
    (pairGroup o i : ℕ) = pairIndex o (i : ℕ) := by
  cases o <;> simp [pairGroup, pairIndex, DuplicatedSignsSpec.pairIndex, Nat.cast_add]

private theorem pairGroup_card {m : ℕ} (o : Bool) (j : Fin (m + 1)) :
    ((Finset.univ : Finset (Fin m)).filter (fun i => pairGroup o i = j)).card ≤ 2 := by
  let s := (Finset.univ : Finset (Fin m)).filter (fun i => pairGroup o i = j)
  have hm (i : Fin m) (hi : i ∈ s) : i.val + (if o then 1 else 0) = 2 * j.val ∨
      i.val + (if o then 1 else 0) = 2 * j.val + 1 := by
    have he := congrArg Fin.val (Finset.mem_filter.mp hi).2
    change (i.val + (if o then 1 else 0)) / 2 = j.val at he
    omega
  let e (i : Fin m) := (i.val + (if o then 1 else 0)) % 2
  have inj : Set.InjOn e ↑s := by
    intro i hi k hk hk'
    have hi' := hm i hi
    have hj' := hm k hk
    dsimp [e] at hk'
    exact Fin.ext (by omega)
  rw [← Finset.card_image_of_injOn inj]
  refine (Finset.card_le_card (t := {0, 1}) ?_).trans Finset.card_le_two
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  simp only [Finset.mem_insert, Finset.mem_singleton, e]
  omega

/-- Within a fixed offset, aggregate by the independent pair signs. -/
private theorem offset_information_le {m : ℕ} (c : WordGrouping m) (o : Bool) :
    (∑ i : Fin m, mutualInformationBits Q (site i ∘ Prod.mk o) (classLabel c ∘ Prod.mk o)) ≤
      2 * letterEntropyBits Q (classLabel c ∘ Prod.mk o) := by
  let A (j : Fin (m + 1)) (p : Path Bool) := p (j.val : ℤ)
  let B := classLabel c ∘ Prod.mk o
  have hA (j : Fin (m + 1)) : Measurable (A j) := measurable_pi_apply _
  have hB : Measurable B := (measurable_classLabel c).comp (measurable_const.prodMk measurable_id)
  let v (j : Fin (m + 1)) := mutualInformationBits Q (A j) B
  have hv (j : Fin (m + 1)) : 0 ≤ v j := mutualInformationNonneg Q (hA j) hB
  have hsum : (∑ j, v j) ≤ letterEntropyBits Q B := by
    have hi : iIndepFun A Q :=
      bits_indep.precomp (fun i j h => Fin.ext (Int.ofNat_inj.mp h))
    exact (mutualInformationWordBounds Q hA hB hi).1.trans
      (mutualInformationWordBounds Q hA hB hi).2
  have he (i : Fin m) : (site i ∘ Prod.mk o) = A (pairGroup o i) := by
    funext p
    exact congrArg p (pairGroup_int o i).symm
  simp_rw [he]
  change (∑ i, v (pairGroup o i)) ≤ 2 * letterEntropyBits Q B
  calc
    _ = ∑ j : Fin (m + 1), ∑ i ∈ Finset.univ.filter (fun i => pairGroup o i = j),
          v (pairGroup o i) := (Finset.sum_fiberwise Finset.univ (pairGroup o) _).symm
    _ ≤ ∑ j : Fin (m + 1), 2 * v j := by
      apply Finset.sum_le_sum
      intro j _
      rw [show (∑ i ∈ Finset.univ.filter (fun i => pairGroup o i = j), v (pairGroup o i)) =
          ∑ _i ∈ Finset.univ.filter (fun i => pairGroup o i = j), v j by
            apply Finset.sum_congr rfl
            intro i hi
            rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast pairGroup_card o j) (hv j)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem groupingInformation : groupingInformationStatement := by
  intro m c
  dsimp only
  have hC := measurable_classLabel c
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have hphase : Measurable (labelToPhase c i) := measurable_of_finite _
    have hcomap : (inferInstance : MeasurableSpace (Phase c i)).comap (phaseLabel c i) ≤
        (inferInstance : MeasurableSpace (Class c)).comap (classLabel c) := by
      change (inferInstance : MeasurableSpace (Phase c i)).comap
        (labelToPhase c i ∘ classLabel c) ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hphase.comap_le
    unfold EntropySpec.mutualInformationBits EntropySpec.conditionalMutualInformationGivenBits
      EntropySpec.conditionalMutualInformationBits EntropySpec.conditionalEntropyGivenBits
    rw [site_entropy i]
    change 1 - _ ≤ conditionalEntropyGivenBits P (site i) Prod.fst - _
    rw [site_condEntropy i]
    exact sub_le_sub_left (conditionalEntropyDecreases P (hcomap.trans le_sup_right)
      (sup_le measurable_fst.comap_le hC.comap_le) (measurable_site i)) _
  · simp_rw [offset_information (measurable_site _) hC, Fintype.sum_bool,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [class_entropy]
    have hle := conditionalEntropyDecreases P bot_le measurable_fst.comap_le hC
    rw [conditionalEntropyBot P hC] at hle
    change conditionalEntropyGivenBits P (classLabel c) Prod.fst ≤ _ at hle
    rw [offset_entropy hC, Fintype.sum_bool] at hle
    linarith [offset_information_le c true, offset_information_le c false]

open private letterEntropyBits_sum from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity

private theorem bool_mass_sum (μ : ProbabilityMeasure Bool) :
    (μ : Measure Bool) {false} + (μ : Measure Bool) {true} = 1 := by
  have h := sum_measure_singleton (μ := (μ : Measure Bool)) (s := Finset.univ)
  rw [Finset.coe_univ, measure_univ, Fintype.sum_bool, add_comm] at h
  exact h

private theorem bool_rotated_arc {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure Bool) (z : Circle) :
    F α (μ.map (fun b => sign b * z)) = (2 * α) * letterEntropyBits (μ : Measure Bool) id := by
  let p := (μ : Measure Bool).real {false}
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsum := bool_mass_sum μ
  have hq : (μ : Measure Bool).real {true} = 1 - p := by
    have he := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at he
    change p + (μ : Measure Bool).real {true} = 1 at he
    linarith
  have hμ : μ.map (fun b => sign b * z) = ArcExamplesSpec.antipodalLaw z p hp := by
    apply Subtype.ext
    change (μ : Measure Bool).map _ = _
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs]
    have hμsum : (μ : Measure Bool) =
        (μ : Measure Bool) {false} • Measure.dirac false + (μ : Measure Bool) {true} • Measure.dirac true := by
      apply Measure.ext_of_singleton
      intro b
      cases b <;> simp [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have hpf : ENNReal.ofReal p = (μ : Measure Bool) {false} :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    have hpt : ENNReal.ofReal (1 - p) = (μ : Measure Bool) {true} := by
      rw [← hq]
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    change _ = (ENNReal.ofReal p • Measure.dirac z + ENNReal.ofReal (1 - p) • Measure.dirac (-z)) s
    rw [hpf, hpt]
    conv_lhs => rw [hμsum]
    simp [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
      sign, DuplicatedSignsSpec.sign,
      Set.indicator, Set.preimage]
  rw [hμ, arc_entropy_antipodal α hα z p hp]
  congr 1
  rw [letterEntropyBits_sum μ id, Fintype.sum_bool]
  simp only [preimage_id]
  change _ = (Real.negMulLog ((μ : Measure Bool).real {true}) + Real.negMulLog p) / Real.log 2
  rw [hq]
  unfold EntropySpec.binaryEntropy
  rw [add_comm]

private theorem finite_arc_mixture {α : ℝ} (hα : IsArcLength α) {ι : Type*}
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (w : ProbabilityMeasure ι) (ν : ι → ProbabilityMeasure Circle)
    (ρ : ProbabilityMeasure Circle)
    (hρ : (ρ : Measure Circle) = ∑ i, (w : Measure ι) {i} • (ν i : Measure Circle)) :
    (∑ i, (w : Measure ι).real {i} * F α (ν i)) ≤ F α ρ := by
  have hm : AEMeasurable ν (w : Measure ι) := (measurable_of_finite ν).aemeasurable
  obtain ⟨he, hg⟩ := arcEntropy_finiteMixture_gap α hα w ν hm
  have heq : ArcSpec.barycentre w ν hm = ρ := Subtype.ext (he.trans hρ.symm)
  rw [heq] at hg
  have hn : 0 ≤ (2 / Real.log 2) *
      (∑ i, (w : Measure ι).real {i} * ArcSpec.arcDistance α (ν i) ρ ^ 2) := by positivity
  linarith

private def fibreLaw {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (s : Set Ω) :
    ProbabilityMeasure Ω :=
  if hs : (μ : Measure Ω) s = 0 then μ else
    ⟨(μ : Measure Ω)[|s], ProbabilityTheory.cond_isProbabilityMeasure hs⟩

private theorem fibreLaw_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) {s : Set Ω} (hs : (μ : Measure Ω) s ≠ 0) :
    (fibreLaw μ s : Measure Ω) = (μ : Measure Ω)[|s] := by simp [fibreLaw, hs]

private theorem map_fibre_mixture {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : ProbabilityMeasure Ω) {g : Ω → ι} (hg : Measurable g) {f : Ω → E}
    (hf : Measurable f) :
    (μ.map f : Measure E) = ∑ i, (μ.map g : Measure ι) {i} •
      ((fibreLaw μ (g ⁻¹' {i})).map f : Measure E) := by
  ext s hs
  simp only [ProbabilityMeasure.map_apply' _ hf.aemeasurable hs, Measure.finsetSum_apply _ _ _,
    Measure.smul_apply, smul_eq_mul,
    ProbabilityMeasure.map_apply' _ hg.aemeasurable (measurableSet_singleton _)]
  calc
    _ = ∑ i, (μ : Measure Ω) (g ⁻¹' {i} ∩ f ⁻¹' s) := by
      have h := congrArg (fun ν : Measure Ω => ν (f ⁻¹' s))
        (ProbabilityTheory.sum_meas_smul_cond_fiber hg (μ : Measure Ω))
      rw [Measure.finsetSum_apply _ _ _] at h
      simp only [Measure.smul_apply, smul_eq_mul, mul_comm ((μ : Measure Ω) _),
        ProbabilityTheory.cond_mul_eq_inter (hg (measurableSet_singleton _))] at h
      exact h.symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hz : (μ : Measure Ω) (g ⁻¹' {i}) = 0
      · simp [hz, measure_inter_null_of_null_left _ hz]
      · rw [fibreLaw_of_ne_zero μ hz, mul_comm,
          ProbabilityTheory.cond_mul_eq_inter (hg (measurableSet_singleton i))]

private def residual {m : ℕ} (c : WordGrouping m) (i : Fin m) (p : DuplicatedGapSpec.Sample) : Circle :=
  sign (site i p) * (assigned c p i)⁻¹

private theorem measurable_residual {m : ℕ} (c : WordGrouping m) (i : Fin m) :
    Measurable (residual c i) :=
  (measurable_sign.comp (measurable_site i)).mul
    (((measurable_pi_apply i).comp (measurable_assigned c)).inv)

/-- Each conditional residual at a single site is a rotated sign law. -/
private theorem single_residual {α : ℝ} (hα : IsArcLength α) {m : ℕ}
    (c : WordGrouping m) (i : Fin m) :
    (2 * α) * conditionalEntropyGivenBits P (site i) (phaseLabel c i) ≤
      F α (sampleLaw.map (residual c i)) := by
  classical
  let := Fintype.ofFinite (Phase c i)
  let g := phaseLabel c i
  let w := sampleLaw.map g
  let ν (a : Phase c i) := (fibreLaw sampleLaw (g ⁻¹' {a})).map (residual c i)
  have h := finite_arc_mixture hα w ν (sampleLaw.map (residual c i))
    (map_fibre_mixture sampleLaw (measurable_phaseLabel c i) (measurable_residual c i))
  rw [condEntropy_fibres P (measurable_site i) (measurable_phaseLabel c i), Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  have hg := measurable_phaseLabel c i
  have hs : MeasurableSet (g ⁻¹' {a}) := hg (measurableSet_singleton a)
  have hw : (w : Measure (Phase c i)) {a} = P (g ⁻¹' {a}) :=
    Measure.map_apply hg (measurableSet_singleton a)
  rw [measureReal_def, hw, ← mul_assoc, mul_comm (2 * α), mul_assoc]
  by_cases hz : P (g ⁻¹' {a}) = 0
  · have hz' : P (phaseLabel c i ⁻¹' {a}) = 0 := hz
    simp [hz, hz']
  congr 1
  let κ := fibreLaw sampleLaw (g ⁻¹' {a})
  let f (b : Bool) := sign b * a.val⁻¹
  have hf : Measurable f := measurable_of_countable _
  have he : ν a = (κ.map (site i)).map f := by
    apply Subtype.ext
    have hae : ∀ᵐ p ∂(κ : Measure DuplicatedGapSpec.Sample), p ∈ g ⁻¹' {a} := by
      rw [fibreLaw_of_ne_zero sampleLaw hz]
      exact ae_cond_mem hs
    change (κ : Measure _).map (residual c i) = ((κ : Measure _).map (site i)).map f
    rw [Measure.map_map hf (measurable_site i)]
    apply Measure.map_congr
    filter_upwards [hae] with p hp
    have hp' : g p = a := hp
    change sign (site i p) * (g p).val⁻¹ = _
    rw [hp']
    rfl
  rw [he, bool_rotated_arc hα]
  change _ = (2 * α) * letterEntropyBits ((κ : Measure _).map (site i)) id
  rw [entropy_map (κ : Measure _) (measurable_site i) measurable_id]
  congr 1
  exact congrArg (fun μ : Measure DuplicatedGapSpec.Sample => letterEntropyBits μ (site i))
    (fibreLaw_of_ne_zero sampleLaw hz).symm

private def uniformSite (m : ℕ) [NeZero m] : ProbabilityMeasure (Fin m) :=
  ⟨uniformOn univ, inferInstance⟩

private theorem uniformSite_mass {m : ℕ} [NeZero m] (i : Fin m) :
    (uniformSite m : Measure (Fin m)) {i} = (m : ℝ≥0∞)⁻¹ := by
  change uniformOn (univ : Set (Fin m)) {i} = _
  simpa using (uniformOn_apply_finset (s := (Finset.univ : Finset (Fin m))) (t := {i}))

private theorem pooled_mixture {m : ℕ} [NeZero m] (c : WordGrouping m) :
    (pooledResidual (groupingJointLaw (ProcessSpec.wordLaw m law) c) : Measure Circle) =
      ∑ i, (uniformSite m : Measure (Fin m)) {i} • (sampleLaw.map (residual c i) : Measure Circle) := by
  let Γ := groupingJointLaw (ProcessSpec.wordLaw m law) c
  let f (x : (CircleWord m × CircleWord m) × Fin m) := x.1.1 x.2 * (x.1.2 x.2)⁻¹
  have hf : Measurable f := measurable_groupingResidual m
  ext s hs
  change ((Γ : Measure _).prod (uniformSite m : Measure _) |>.map f) s = _
  rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs), lintegral_fintype,
    Measure.finsetSum_apply _ _ _]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, smul_eq_mul, mul_comm, joint_law c,
    Measure.map_apply ((measurable_wordSample m).prodMk (measurable_assigned c))
      ((measurable_prodMk_right (y := i)) (hf hs)),
    ProbabilityMeasure.map_apply' _ (measurable_residual c i).aemeasurable hs]
  rfl

theorem groupingResidual : groupingResidualStatement := by
  intro α hα m hm c
  dsimp only
  have hb : 0 ≤ 2 * α := by linarith [hα.2.1]
  constructor
  · have h := finite_arc_mixture hα (uniformSite m) (fun i => sampleLaw.map (residual c i))
      (pooledResidual (groupingJointLaw (ProcessSpec.wordLaw m law) c)) (pooled_mixture c)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      fun i _ => single_residual hα c i
    have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    simp_rw [measureReal_def, uniformSite_mass, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum] at h
    rw [inv_mul_le_iff₀ hm'] at h
    rw [← Finset.mul_sum] at hsum
    exact hsum.trans (by simpa only [mul_comm] using h)
  · apply mul_le_mul_of_nonneg_left _ hb
    have h := (groupingInformation c).1.trans (groupingInformation c).2
    unfold EntropySpec.mutualInformationBits at h
    simp_rw [site_entropy] at h
    rw [Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith

private def constantGrouping (m : ℕ) : WordGrouping m :=
  ⟨fun _ => 1, measurable_const, Set.finite_range_const⟩

private theorem constant_residual {α : ℝ} (hα : IsArcLength α) {m : ℕ} [NeZero m] :
    F α (pooledResidual (groupingJointLaw (ProcessSpec.wordLaw m law) (constantGrouping m))) =
      2 * α := by
  let ν := fairBit.map (fun b => sign b * (1 : Circle))
  have hν (i : Fin m) : sampleLaw.map (residual (constantGrouping m) i) = ν := by
    apply Subtype.ext
    let f (b : Bool) := sign b * (1 : Circle)
    change (P).map (residual (constantGrouping m) i) = (fairBit : Measure Bool).map f
    rw [← siteLaw i, Measure.map_map (measurable_of_countable f) (measurable_site i)]
    congr 1
    funext p
    change sign (site i p) * (1 : Circle)⁻¹ = sign (site i p) * 1
    rw [inv_one]
  have he : pooledResidual (groupingJointLaw (ProcessSpec.wordLaw m law) (constantGrouping m)) = ν := by
    apply Subtype.ext
    change (pooledResidual (groupingJointLaw (ProcessSpec.wordLaw m law) (constantGrouping m)) :
      Measure Circle) = (ν : Measure Circle)
    rw [pooled_mixture]
    simp_rw [hν]
    rw [← Finset.sum_smul, sum_measure_singleton, Finset.coe_univ, measure_univ, one_smul]
  rw [he, bool_rotated_arc hα, entropy_fair, mul_one]

theorem groupingInfimum_eq : groupingInfimumStatement := by
  intro α hα m hm
  let W := ProcessSpec.wordLaw m law
  have hl (c : WordGrouping m) :
      (2 * α) * (m : ℝ) ≤ GroupingSpec.groupingCost α 2 (groupingJointLaw W c) := by
    have h := (groupingResidual hα c).2.trans (groupingResidual hα c).1
    change _ ≤ 2 * groupingClassEntropy (groupingJointLaw W c) +
      (m : ℝ) * F α (pooledResidual (groupingJointLaw W c))
    have hC : 0 ≤ groupingClassEntropy (groupingJointLaw W c) :=
      div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))
    have ha := hα.2.2
    nlinarith [mul_nonneg hC (show 0 ≤ 1 - 2 * α by linarith)]
  change (⨅ c : WordGrouping m, GroupingSpec.groupingCost α 2 (groupingJointLaw W c)) = _
  apply le_antisymm
  · have hb : BddBelow (range (fun c : WordGrouping m =>
          GroupingSpec.groupingCost α 2 (groupingJointLaw W c))) :=
      ⟨_, by rintro _ ⟨c, rfl⟩; exact hl c⟩
    refine (ciInf_le hb (constantGrouping m)).trans_eq ?_
    change 2 * groupingClassEntropy (groupingJointLaw W (constantGrouping m)) +
      (m : ℝ) * F α (pooledResidual (groupingJointLaw W (constantGrouping m))) = _
    rw [constant_residual hα, class_entropy]
    have hc : letterEntropyBits P (classLabel (constantGrouping m)) = 0 := by
      have he : Set.range (classLabel (constantGrouping m)) =
          {⟨1, ⟨1, rfl⟩⟩} := by
        ext x
        constructor
        · rintro ⟨p, rfl⟩
          exact Set.mem_singleton_iff.mpr (Subtype.ext rfl)
        · intro hx
          subst x
          exact ⟨(false, fun _ => false), Subtype.ext rfl⟩
      have h := letterEntropyRangeBound P (measurable_classLabel (constantGrouping m))
      rw [he, Set.ncard_singleton, Nat.cast_one, Real.log_one, zero_div] at h
      exact le_antisymm h.2 h.1
    rw [hc, mul_zero, zero_add, mul_comm]
  · let : Nonempty (WordGrouping m) := ⟨constantGrouping m⟩
    exact le_ciInf hl

theorem groupingGapLimit : groupingGapLimitStatement := by
  intro α hα
  have hpos : 0 < (2 * α) ^ 2 / 2 := by have := hα.2.1; positivity
  have h := (arcBlockEntropy_limit α hα law stationary).comp (tendsto_add_atTop_nat 1)
  have h' := tendsto_const_nhds (x := 2 * α) |>.sub h
  have hrate : 2 * α - (2 * α - (2 * α) ^ 2 / 2) = (2 * α) ^ 2 / 2 := by ring
  rw [arcRate α hα, hrate] at h'
  have hlimit : Tendsto (gapRatio α) atTop (𝓝 ((2 * α) ^ 2 / 2)) := by
    convert h' using 1
    funext n
    change (groupingInfimum α 2 (ProcessSpec.wordLaw (n + 1) law) -
      ArcSpec.arcWordEntropy α (ProcessSpec.wordLaw (n + 1) law)) / (↑(n + 1) : ℝ) = _
    rw [groupingInfimum_eq hα, sub_div, mul_div_cancel_right₀ _ (by positivity)]
    rfl
  exact ⟨hlimit, hpos, hlimit.liminf_eq ▸ hpos, erasure⟩

end
end ShiftLimits.DuplicatedGap
