import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingResidual
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSelections
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingResidual

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingSelectionsSpec
open CodingSeedSpec CodingTransportSpec CodingResidualSpec

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open private le_aeClosure closure_le closure_sup closure_invariant_sup from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
open private cutoff_invariant from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
open private conditional_pythagoras integrable_square sum_level_drops
  condExp_abs_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}

private theorem closure_eq_of_ac {μ ν : Measure Ω} {L K : MeasurableSpace Ω}
    (h : μ ≪ ν) (he : @aeClosure Ω mΩ ν L = @aeClosure Ω mΩ ν K) :
    @aeClosure Ω mΩ μ L = @aeClosure Ω mΩ μ K := by
  let _ : MeasurableSpace Ω := mΩ
  have mono (m : MeasurableSpace Ω) : @aeClosure Ω mΩ ν m ≤ @aeClosure Ω mΩ μ m :=
    fun _ ⟨B, hB, hAB⟩ => ⟨B, hB, h.ae_le hAB⟩
  exact le_antisymm
    (closure_le ((le_aeClosure ν L).trans ((le_of_eq he).trans (mono K))))
    (closure_le ((le_aeClosure ν K).trans ((le_of_eq he.symm).trans (mono L))))

theorem initialData : initialDataStatement := by
  intro Ω mΩ P H b d hp
  dsimp only
  let a : ℕ+ := b * d
  let Q := P.toPrefixData
  let L := initial P H
  let _ : MeasurableSpace Ω := mΩ
  let k := scaleCutoff a unitCutoff
  have hν : cond (P.M k) (Q.phase a) ≪ Q.reference.restrict (Q.phase a) :=
    Measure.smul_absolutelyContinuous.trans
      ((CodingModel.prefix_absolutelyContinuous Q k).restrict _)
  have h := CodingTransport.dilationInformation P a H
  refine ⟨CodingTransport.smoothPhase Q a H hp, ?_, ?_, ?_⟩
  · exact (show Q.invariant ≤ L from le_sup_left) _ (cutoff_invariant Q k)
  · exact closure_eq_of_ac (CodingModel.prefix_absolutelyContinuous Q _) <|
      h.2.1.trans (closure_invariant_sup Q L le_sup_left).symm
  · exact closure_eq_of_ac hν h.2.2.2

private theorem condExp_pullback {m₀ K N : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D : Ω → Ω} (hD : @MeasurePreserving Ω Ω m₀ m₀ D μ ν) (hK : K ≤ m₀) (hN : N ≤ m₀)
    (hread : N.comap D ≤ K) (htests : K ≤ @aeClosure Ω m₀ μ (N.comap D))
    {f : Ω → ℝ} (hf : Integrable f ν) :
    (ν[f | N] ∘ D) =ᵐ[μ] μ[f ∘ D | K] := by
  let _ : MeasurableSpace Ω := m₀
  have ht : Integrable (ν[f | N]) ν := integrable_condExp
  have hq : Integrable (ν[f | N] ∘ D) μ :=
    (show Integrable (ν[f | N]) (Measure.map D μ) by rwa [hD.map_eq]).comp_measurable hD.measurable
  have hm : Measurable[K] (ν[f | N] ∘ D) :=
    (stronglyMeasurable_condExp.measurable.comp
      (Measurable.of_comap_le hread))
  refine ae_eq_condExp_of_forall_setIntegral_eq hK
    ((hD.map_eq.symm ▸ hf).comp_measurable hD.measurable)
    (fun _ _ _ => hq.integrableOn) (fun A hA _ => ?_) hm.aestronglyMeasurable
  obtain ⟨_, ⟨B, hB, rfl⟩, hAB⟩ := htests A hA
  rw [Measure.restrict_congr_set hAB]
  have hBm := hN _ hB
  have hset (g : Ω → ℝ) (hg : Integrable g ν) :
      (∫ x in D ⁻¹' B, (g ∘ D) x ∂μ) = ∫ y in B, g y ∂ν := by
    rw [← integral_indicator (hD.measurable hBm), ← integral_indicator hBm, ← hD.map_eq]
    exact (integral_map hD.measurable.aemeasurable
      ((hD.map_eq.symm ▸ hg).aestronglyMeasurable.indicator hBm)).symm
  rw [hset _ integrable_condExp, hset _ hf, setIntegral_condExp hN hf hB]

private theorem lowerInformation_le (O : Observable P) (H : ℕ) (b d : ℕ+)
    (A : Finset ℤ) : lowerInformation O H b d A ≤ P.toPrefixData.completedSpace := by
  refine sup_le (CodingModel.information_le_completed _ _) (iSup_le fun j => ?_)
  exact ((CodingObservable.letter_properties O j.val).1.comp_quasiMeasurePreserving
    (CodingObservable.dilation_nonsingular P (b * d))).measurable'.comap_le

private theorem lowerInformation_mono (O : Observable P) (H : ℕ) (b d : ℕ+)
    {A B : Finset ℤ} (h : A ⊆ B) :
    lowerInformation O H b d A ≤ lowerInformation O H b d B := by
  refine sup_le_sup le_rfl (iSup_le fun i => ?_)
  exact le_iSup (fun j : B =>
    MeasurableSpace.comap (letter O j.val ∘ upperSample P b d) inferInstance)
    ⟨i.val, h i.property⟩

private theorem increment_le_add {m₀ L A B : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsFiniteMeasure μ] {g r : Ω → ℝ}
    (hg : MemLp g 2 μ) (hr : MemLp r 2 μ) :
    let E := fun f : Ω → ℝ => μ[(fun x => (μ[f | B] x - μ[f | A] x) ^ 2) | L]
    E (g + r) ≤ᵐ[μ] (2 : ℝ) • E g + (2 : ℝ) • E r := by
  dsimp only
  let e := fun (f : Ω → ℝ) (x : Ω) => (μ[f | B] x - μ[f | A] x) ^ 2
  have he (f : Ω → ℝ) (hf : MemLp f 2 μ) : Integrable (e f) μ :=
    integrable_square ((hf.condExp (by norm_num)).sub (hf.condExp (by norm_num)))
  have hlinear (K : MeasurableSpace Ω) := condExp_add
    (hg.integrable (by norm_num)) (hr.integrable (by norm_num)) K
  have hm : e (g + r) ≤ᵐ[μ] (2 : ℝ) • e g + (2 : ℝ) • e r := by
    filter_upwards [hlinear A, hlinear B] with x ha hb
    simp only [e, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at *
    rw [ha, hb]
    nlinarith [sq_nonneg ((μ[g | B] x - μ[g | A] x) - (μ[r | B] x - μ[r | A] x))]
  have h := condExp_mono (m := L) (he _ (hg.add hr))
    (((he _ hg).smul (2 : ℝ)).add ((he _ hr).smul (2 : ℝ))) hm
  have hadd := condExp_add ((he _ hg).smul (2 : ℝ)) ((he _ hr).smul (2 : ℝ)) L
  filter_upwards [h, hadd, condExp_smul (2 : ℝ) (e g) L, condExp_smul (2 : ℝ) (e r) L]
    with x hh ha hg' hr'
  exact hh.trans_eq (by rw [ha, Pi.add_apply, hg', hr', ← Pi.add_apply])

private theorem increment_formula {m₀ L A B : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hLA : L ≤ A) (hAB : A ≤ B) (hB : B ≤ m₀) (hf : MemLp f 2 μ) :
    μ[(fun x => (μ[f | B] x - μ[f | A] x) ^ 2) | L] =ᵐ[μ]
      μ[(fun x => (μ[f | B] x) ^ 2) | L] - μ[(fun x => (μ[f | A] x) ^ 2) | L] := by
  have hp := conditional_pythagoras hLA (hAB.trans hB)
    (hf.condExp (m := B) (by norm_num)) (hf.condExp (m := A) (by norm_num))
    stronglyMeasurable_condExp (condExp_condExp_of_le hAB hB)
  exact hp

theorem conditionalResidual : conditionalResidualStatement := by
  intro Ω mΩ P O H b d n Y hY hb
  let μ := seedLaw P
  let L := initial P H
  let _ : MeasurableSpace Ω := mΩ
  let K := lowerInformation O H b d
  let g := fun (i : Fin n) x => Y x i
  let v := fun (i : Fin n) x => word O n x i
  let r := fun (i : Fin n) => v i - g i
  letI : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability _ _
  have hg (i : Fin n) : MemLp (g i) 2 μ :=
    MemLp.of_bound ((measurable_pi_apply i).comp hY).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x i)
  have hv (i : Fin n) : MemLp (v i) 2 μ := by
    have h := CodingObservable.letter_properties O (i.val : ℤ)
    exact MemLp.of_bound h.1.measurable'.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using (show |v i x| ≤ 1 from h.2.2 x))
  have hr (i : Fin n) : MemLp (r i) 2 μ := (hv i).sub (hg i)
  let energy := fun (i : Fin n) (A : Finset ℤ) =>
    μ[(fun x => (μ[r i | K A] x) ^ 2) | L]
  have hle (i : Fin n) (A B : Finset ℤ) :
      lowerIncrement O H b d (v i) A B ≤ᵐ[μ]
        (2 : ℝ) • lowerIncrement O H b d (g i) A B + (2 : ℝ) • lowerIncrement O H b d (r i) A B := by
    have eq : g i + r i = v i := by ext x; change g i x + (v i x - g i x) = v i x; ring
    simpa only [lowerIncrement, eq, μ, L, K] using
      (increment_le_add (L := L) (A := K A) (B := K B) (hg i) (hr i))
  have hform (i : Fin n) (A B : Finset ℤ) :
      ∀ᵐ x ∂μ, A ⊆ B →
        lowerIncrement O H b d (r i) A B x = energy i B x - energy i A x := by
    by_cases h : A ⊆ B
    · filter_upwards [increment_formula (show L ≤ K A from le_sup_left)
        (lowerInformation_mono O H b d h) (lowerInformation_le O H b d B) (hr i)]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hn (i : Fin n) (A B : Finset ℤ) :
      0 ≤ᵐ[μ] lowerIncrement O H b d (r i) A B :=
    condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
  have hbound (i : Fin n) (A : Finset ℤ) :
      ∀ᵐ x ∂μ, 0 ≤ energy i A x ∧
        energy i A x ≤ μ[(fun x => |r i x| ^ 2) | L] x := by
    have h := conditional_pythagoras (show L ≤ K A from le_sup_left)
      (lowerInformation_le O H b d A) (hr i) ((hr i).condExp (by norm_num))
      stronglyMeasurable_condExp EventuallyEq.rfl
    have h₁ : 0 ≤ᵐ[μ] μ[(fun x => (r i x - μ[r i | K A] x) ^ 2) | L] :=
      condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    have h₂ : 0 ≤ᵐ[μ] energy i A :=
      condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    filter_upwards [h, h₁, h₂] with x hx hx₁ hx₂
    refine ⟨hx₂, ?_⟩
    rw [hx] at hx₁
    simpa only [sq_abs, Pi.sub_apply, energy] using (sub_nonneg.mp hx₁)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun A => ae_all_iff.mpr (hle i A),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun A => ae_all_iff.mpr (hform i A),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun A => ae_all_iff.mpr (hn i A),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hbound i)] with x hle hf hn hb
  intro C w ξ i
  dsimp only
  refine ⟨fun s => hle i _ _, fun s => hn i _ _, ?_⟩
  let y := upperSample P b d x
  let I := window P H y ξ
  let score := positionScore P H C w y
  let S := scoreLevels P H C w y ξ
  let F := fun T : Finset ℝ => energy i (I.filter fun j => score j ∈ T) x
  have hlt (s : ℝ) : (I.filter fun j => score j ∈ S.filter (s < ·)) =
      beforeGroup P H C w y ξ s := by
    ext j
    simp only [Finset.mem_filter, beforeGroup]
    exact ⟨fun ⟨hj, _, hs⟩ => ⟨hj, hs⟩, fun ⟨hj, hs⟩ =>
      ⟨hj, Finset.mem_image_of_mem score hj, hs⟩⟩
  have hge (s : ℝ) : (I.filter fun j => score j ∈ S.filter (s ≤ ·)) =
      revealedIndices P H C w y ξ s := by
    ext j
    simp only [Finset.mem_filter, revealedIndices]
    exact ⟨fun ⟨hj, _, hs⟩ => ⟨hj, hs⟩, fun ⟨hj, hs⟩ =>
      ⟨hj, Finset.mem_image_of_mem score hj, hs⟩⟩
  change (∑ s ∈ S, groupIncrement O H C w b d ξ (r i) x s) ≤ _
  calc
    _ = ∑ s ∈ S, ((-F) (S.filter (s < ·)) - (-F) (S.filter (s ≤ ·))) := by
      apply Finset.sum_congr rfl
      intro s _
      have hsubset : beforeGroup P H C w y ξ s ⊆ revealedIndices P H C w y ξ s := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
          (Finset.mem_filter.mp hj).2.le⟩
      simpa only [groupIncrement, F, Pi.neg_apply, hlt, hge, neg_sub_neg] using hf i _ _ hsubset
    _ = (-F) ∅ - (-F) S := sum_level_drops S (-F)
    _ ≤ _ := by
      simp only [F, Pi.neg_apply, neg_sub_neg]
      exact (sub_le_self _ (hb i _).1).trans (hb i _).2

open private measurable_local_coordinate prefixCompletion_ae_iff
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws
open private markProbability_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins

private theorem weight_local {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (c : CodingWeightSpec.Cutoff primes) (hπ : π.usesPrimes primes)
    {z z' : ProfiniteInt} (he : ∀ p ∈ primes, z p = z' p) :
    CodingWeightSpec.weight π c z = CodingWeightSpec.weight π c z' := by
  classical
  unfold CodingWeightSpec.weight
  apply Finset.sum_congr rfl
  intro a ha
  have eqRes : ProfiniteInt.residue a.val z = ProfiniteInt.residue a.val z' := by
    apply (ProfiniteInt.crt a.val).injective
    change (ProfiniteInt.crt a.val) ((ProfiniteInt.crt a.val).symm (ProfiniteInt.localResidues a.val z)) =
      (ProfiniteInt.crt a.val) ((ProfiniteInt.crt a.val).symm (ProfiniteInt.localResidues a.val z'))
    simp only [RingEquiv.apply_symm_apply]
    funext p
    have hp := hπ a ha (ProfiniteInt.primeIndex p) (Nat.dvd_of_mem_primeFactors p.property)
    rw [show ProfiniteInt.localResidues a.val z p =
      LocalUniformity.Compatible.residue _ _ (z (ProfiniteInt.primeIndex p)) from rfl,
      show ProfiniteInt.localResidues a.val z' p =
      LocalUniformity.Compatible.residue _ _ (z' (ProfiniteInt.primeIndex p)) from rfl, he _ hp]
  by_cases hz : ProfiniteInt.Divides a.val z
  · have hz' : ProfiniteInt.Divides a.val z' := eqRes.symm.trans hz
    simp only [hz, hz', ite_true]
    congr 1
    apply c.dependsOn
    intro p hp
    have e₁ := congrFun (CodingWeight.mul_quotient a z hz) p
    have e₂ := congrFun (CodingWeight.mul_quotient a z' hz') p
    have heq : CodingWeightSpec.quotient a z p = CodingWeightSpec.quotient a z' p :=
      mul_left_cancel₀ (show (a.val : PrimeIntegers p) ≠ 0 from Nat.cast_ne_zero.mpr a.ne_zero)
        (e₁.trans ((he p hp).trans e₂.symm))
    exact congrArg (LocalUniformity.Compatible.valuation p.val) heq
  · have hz' : ¬ ProfiniteInt.Divides a.val z' := fun h => hz (eqRes.trans h)
    simp only [hz, hz', ite_false]

private theorem measurable_seedWeight {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (c : CodingWeightSpec.Cutoff primes)
    (hπ : π.usesPrimes primes) (H : ℕ) (hp : ∀ p ∈ primes, (p.val : ℝ) ≤ H) (j : ℤ)
    (P : PrefixModel Ω) :
    Measurable[initial P H] (fun x => CodingWeightSpec.weight π c (P.z x + (j : ProfiniteInt))) := by
  classical
  let z₀ (x : Ω) : ProfiniteInt := fun p =>
    if p ∈ primes then (P.z x + (j : ProfiniteInt)) p else 0
  have hm : Measurable[initial P H] z₀ := by
    apply @Measurable.of_eval _ _ _ (initial P H) _ _
    intro p
    by_cases hm : p ∈ primes
    · simpa [z₀, hm] using measurable_local_coordinate P H p (hp p hm) j
    · simpa [z₀, hm] using (measurable_const :
        Measurable[initial P H] (fun _ : Ω => (0 : PrimeIntegers p)))
  convert (CodingWeight.measurable_weight π c).comp hm using 1
  funext x
  exact weight_local π c hπ (fun p hp => by simp [z₀, hp])

private theorem integral_completedPrefix (P : PrefixModel Ω) (t : Cutoff)
    {f : Ω → ℝ} (hf : Measurable[P.toPrefixData.completedSpace] f) :
    ∫ x, f x ∂completedPrefix P.toPrefixData t = ∫ x, f x ∂P.M t := by
  let Q := P.toPrefixData
  have ha : AEMeasurable f (P.M t) :=
    (show NullMeasurable f Q.reference from hf).aemeasurable.mono_ac
      (CodingModel.prefix_absolutelyContinuous Q t)
  let g := ha.mk f
  have hg : Measurable g := ha.measurable_mk
  have hg' : Measurable[Q.completedSpace] g := fun A hA => (hg hA).nullMeasurableSet
  have he : f =ᵐ[completedPrefix Q t] g := by
    change ∀ᵐ x ∂completedPrefix Q t, f x = g x
    rw [ae_iff]
    change completedPrefix Q t {x | f x = g x}ᶜ = 0
    rw [CodingSeed.completedPrefix_apply Q t (measurableSet_eq_fun hf hg').compl]
    exact ae_iff.mp ha.ae_eq_mk
  have hi : Measurable[Q.completedSpace, mΩ] (id : Ω → Ω) :=
    fun A hA => hA.nullMeasurableSet
  have hmap : @Measure.map Ω Ω Q.completedSpace mΩ id (completedPrefix Q t) = P.M t := by
    ext A hA
    rw [Measure.map_apply hi hA, Set.preimage_id,
      CodingSeed.completedPrefix_apply _ _ hA.nullMeasurableSet]
  have hgEq : f =ᵐ[P.M t] g := ha.ae_eq_mk
  rw [integral_congr_ae he, integral_congr_ae hgEq]
  exact ((integral_map hi.aemeasurable
    (show @AEStronglyMeasurable Ω ℝ _ mΩ mΩ g
        (@Measure.map Ω Ω Q.completedSpace mΩ id (completedPrefix Q t)) from
      hg.aestronglyMeasurable)).symm).trans (congrArg (fun ν => ∫ x, g x ∂ν) hmap)

private theorem selectionWeight_nonneg (P : PrefixModel Ω) {H : ℕ} {C D : ℝ}
    (hθ : 0 ≤ markProbability H D) (w : Marks H C) (b d : ℕ+) (n : ℕ) (y : Ω) :
    0 ≤ selectionWeight P H C D w b d n y := by
  unfold selectionWeight CodingHitsSpec.rowWeight
  apply Finset.prod_nonneg
  intro i _
  unfold CodingHitsSpec.hitWeight CodingHitsSpec.markAverage
  split
  · exact zero_le_one
  · exact div_nonneg
      (Finset.sum_nonneg fun p _ => div_nonneg (by split <;> norm_num) hθ)
      (Nat.cast_nonneg _)

private theorem retained_bounds (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (w : Marks H C)
    (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ s : ℝ) :
    retainedIndicator P H C w b d i y ξ s ∈ Set.Icc 0 1 := by
  unfold retainedIndicator
  split <;> norm_num

open private measurable_from_finset measurable_from_pieces measurable_window_mem
  measurable_threshold from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private mem_groupPrimes_iff initial_measurableSet_divides
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSelections

private theorem measurable_levelData {X : Type*} [MeasurableSpace X]
    (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (b d : ℕ+) {n : ℕ}
    {y : X → Ω} {w : X → Marks H C} {ξ s : X → ℝ}
    (hy : Measurable[_, initial P H] y) (hw : Measurable w)
    (hξ : Measurable ξ) (hs : Measurable s) (hp : CodingVersionsSpec.PoolReadable H C) :
    Measurable (fun x => beforeGroup P H C (w x) (y x) (ξ x) (s x)) ∧
    Measurable (fun x => revealedIndices P H C (w x) (y x) (ξ x) (s x)) ∧
    (∀ i : Fin n, Measurable (fun x => retainedIndicator P H C (w x) b d i (y x) (ξ x) (s x))) := by
  classical
  have htuple : Measurable[_, (initial P H).prod inferInstance] (fun x => (y x, w x, ξ x, s x)) :=
    hy.prodMk (hw.prodMk (hξ.prodMk hs))
  have hwin j := (measurable_window_mem P H C j).comp htuple
  have hscore j := (measurable_threshold P H C hp j).comp htuple
  have hG j : MeasurableSet {x | j ∈ scoreGroup P H C (w x) (y x) (ξ x) (s x)} :=
    by simpa only [scoreGroup, Finset.mem_filter, Function.comp_apply] using
      ((hwin j).and ((hscore j).eq hs)).setOf
  have hdiv (p : pool H C) (j : ℤ) :
      MeasurableSet {x | ProfiniteInt.Divides p.val.val (P.z (y x) + (j : ProfiniteInt))} :=
    hy (initial_measurableSet_divides P H p.val (by exact_mod_cast hp p.val p.property) j)
  have hgroup (p : pool H C) :
      MeasurableSet {x | p ∈ groupPrimes P H C (w x) (y x) (ξ x) (s x)} := by
    simp only [mem_groupPrimes_iff, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
    exact MeasurableSet.iUnion fun j => (hG j).inter
      ((MeasurableSet.iInter fun k => by
        by_cases hk : k < j
        · simpa [hk, Set.compl_setOf] using (hG k).compl
        · simp [hk]).inter
          ((measurableSet_lt measurable_const ((measurable_pi_apply p).comp hw)).inter
            (hdiv p j)))
  have hhit (i : Fin n) : MeasurableSet {x | HitsGroup P H C (w x) b d i (y x) (ξ x) (s x)} := by
    simp only [HitsGroup, Finset.Nonempty, Finset.mem_inter, CodingHitsSpec.hitPrimes,
      Finset.mem_filter, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun p => (hgroup p).inter
      ((MeasurableSet.const _).inter (hdiv p _))
  refine ⟨measurable_finset_iff.mpr fun j => ?_,
    measurable_finset_iff.mpr fun j => ?_, fun i => ?_⟩
  · simpa only [beforeGroup, Finset.mem_filter, Function.comp_apply] using (hwin j).and (hs.lt (hscore j))
  · simpa only [revealedIndices, Finset.mem_filter, Function.comp_apply] using (hwin j).and (hs.le' (hscore j))
  · apply Measurable.ite _ measurable_const measurable_const
    simp only [Retained, Set.ofPred_and, Set.ofPred_forall]
    refine (hhit i).inter (MeasurableSet.iInter fun j => ?_)
    by_cases hj : j < i
    · simpa [hj, Set.compl_setOf] using (hhit j).compl
    · simp [hj]

private theorem measurable_sum_levels {X : Type*} [MeasurableSpace X]
    (I : X → Finset ℤ) (hI : Measurable I) (score : ℤ → X → ℝ) (hs : ∀ j, Measurable (score j))
    (g : X → ℝ → ℝ) (hg : ∀ j, Measurable (fun x => g x (score j x))) :
    Measurable (fun x => ∑ s ∈ (I x).image (fun j => score j x), g x s) := by
  classical
  refine measurable_from_finset I hI (fun W x =>
    ∑ s ∈ W.image (fun j => score j x), g x s) fun W => ?_
  let R (x : X) := W.filter fun j => ∀ k ∈ W, k < j → score k x ≠ score j x
  have hR (j : ℤ) : MeasurableSet {x | j ∈ R x} := by
    simp only [R, Finset.mem_filter, Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun k => ?_)
    by_cases hk : k ∈ W ∧ k < j
    · simpa [hk.1, hk.2, Set.compl_setOf] using (measurableSet_eq_fun (hs k) (hs j)).compl
    · obtain h | h := not_and_or.mp hk
      · simp [h]
      · simp [h]
  have he (x) : (R x).image (fun j => score j x) = W.image (fun j => score j x) := by
    ext s
    constructor
    · rintro h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1
    · rintro h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      let S := W.filter fun k => score k x = score j x
      have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      let k := S.min' hS
      have hk : k ∈ S := S.min'_mem hS
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, ?_⟩,
        (Finset.mem_filter.mp hk).2⟩
      intro l hl hlt he
      exact (not_lt_of_ge (S.min'_le _ (Finset.mem_filter.mpr
        ⟨hl, he.trans (Finset.mem_filter.mp hk).2⟩))) hlt
  have hi (x) : Set.InjOn (fun j => score j x) (R x) := by
    intro j hj k hk he
    rcases lt_trichotomy j k with hh | hh | hh
    · exact ((Finset.mem_filter.mp hk).2 j (Finset.mem_filter.mp hj).1 hh he).elim
    · exact hh
    · exact ((Finset.mem_filter.mp hj).2 k (Finset.mem_filter.mp hk).1 hh he.symm).elim
  have eq : (fun x => ∑ s ∈ W.image (fun j => score j x), g x s) =
      fun x => ∑ j ∈ W, if j ∈ R x then g x (score j x) else 0 := by
    funext x
    rw [← he x, Finset.sum_image (hi x), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    simp [R, hj]
  rw [eq]
  exact Finset.measurable_sum _ fun j _ => (hg j).ite (hR j) measurable_const

set_option maxHeartbeats 450000 in
private theorem measurable_retainedResidual {X : Type*} [MeasurableSpace X]
    (O : Observable P) (H : ℕ) (C : ℝ) (b d : ℕ+) (hpool : CodingVersionsSpec.PoolReadable H C)
    {x : X → Ω} {w : X → Marks H C} {ξ : X → ℝ}
    (hx : Measurable[_, P.toPrefixData.completedSpace] x) (hw : Measurable w) (hξ : Measurable ξ)
    (ρ : ProfiniteInt → ℝ) (hρ : Measurable ρ) {n : ℕ} (Y : Ω → Fin n → ℝ) :
    Measurable (fun z => retainedResidual O H C (w z) b d (ξ z) ρ Y (x z)) := by
  classical
  let Q := P.toPrefixData
  let L := initial P H
  let _ : MeasurableSpace Ω := mΩ
  let y (z : X) := upperSample P b d (x z)
  have hr : L.comap (upperSample P b d) ≤ L :=
    (le_aeClosure Q.reference _).trans
      (le_of_eq (CodingTransport.dilationInformation P (b * d) H).2.1)
  have hy₀ : Measurable[Q.completedSpace, L] (upperSample P b d) :=
    Measurable.of_comap_le (hr.trans (CodingModel.information_le_completed Q H))
  have hy : Measurable[_, L] y := hy₀.comp hx
  let T := Ω × Marks H C × ℝ × ℝ
  let mT : MeasurableSpace T := L.prod inferInstance
  let t : X → T := fun z => (y z, w z, ξ z, 0)
  have htuple : Measurable[_, mT] t :=
    hy.prodMk (hw.prodMk (hξ.prodMk measurable_const))
  let win : T → Finset ℤ := fun z => window P H z.1 z.2.2.1
  have hwindow : Measurable[mT] win :=
    (@measurable_finset_iff ℤ T mT _).mpr (measurable_window_mem P H C)
  have hwin₀ : Measurable (win ∘ t) := hwindow.comp htuple
  have hwin : Measurable (fun z => window P H (y z) (ξ z)) := hwin₀
  let sc (j : ℤ) : T → ℝ := fun z => positionScore P H C z.2.1 z.1 j
  have hsc (j) : Measurable[mT] (sc j) := measurable_threshold P H C hpool j
  have hscore₀ (j) : Measurable (sc j ∘ t) := (hsc j).comp htuple
  have hscore (j) : Measurable (fun z => positionScore P H C (w z) (y z) j) := hscore₀ j
  have hlower (g : Ω → ℝ) (A B : Finset ℤ) :
      Measurable (lowerIncrement O H b d g A B ∘ x) := by
    have h : Measurable[L] (lowerIncrement O H b d g A B) :=
      stronglyMeasurable_condExp.measurable
    exact (h.mono (CodingModel.information_le_completed Q H) le_rfl).comp hx
  change Measurable (fun z => ∑ i : Fin n, ∑ s ∈ (window P H (y z) (ξ z)).image
    (positionScore P H C (w z) (y z)),
      ρ (P.z (x z) + (i.val : ProfiniteInt)) *
        retainedIndicator P H C (w z) b d i (y z) (ξ z) s *
        groupIncrement O H C (w z) b d (ξ z) (fun x => word O n x i - Y x i) (x z) s)
  refine Finset.measurable_sum _ (fun i _ => ?_)
  have hz : Measurable[Q.completedSpace] P.z :=
    fun _ hA => (P.measurable_z hA).nullMeasurableSet
  have hρi : Measurable (fun z => ρ (P.z (x z) + (i.val : ProfiniteInt))) :=
    hρ.comp ((hz.comp hx).add measurable_const)
  let g (z : X) (s : ℝ) :=
    ρ (P.z (x z) + (i.val : ProfiniteInt)) * retainedIndicator P H C (w z) b d i (y z) (ξ z) s *
      groupIncrement O H C (w z) b d (ξ z) (fun x => word O n x i - Y x i) (x z) s
  refine measurable_sum_levels (fun z => window P H (y z) (ξ z)) hwin
    (fun j z => positionScore P H C (w z) (y z) j) hscore g fun j => ?_
  let s (z : X) := positionScore P H C (w z) (y z) j
  let A (z : X) := beforeGroup P H C (w z) (y z) (ξ z) (s z)
  let B (z : X) := revealedIndices P H C (w z) (y z) (ξ z) (s z)
  let r (x : Ω) := word O n x i - Y x i
  obtain ⟨hA, hB, hJ⟩ := measurable_levelData P H C b d (n := n)
    (y := y) (w := w) (ξ := ξ) (s := s) hy hw hξ (hscore j) hpool
  have hincr : Measurable (fun z => lowerIncrement O H b d r (A z) (B z) (x z)) :=
    measurable_from_finset A hA
      (fun S z => lowerIncrement O H b d r S (B z) (x z)) fun S =>
        measurable_from_finset B hB (fun T => lowerIncrement O H b d r S T ∘ x)
          (hlower r S)
  exact (hρi.mul (hJ i)).mul hincr

private theorem measurable_selectionWeight {X : Type*} [MeasurableSpace X]
    {H : ℕ} {C D : ℝ} (b d : ℕ+) (n : ℕ) {z : X → ProfiniteInt}
    {w : X → Marks H C} (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun x => CodingHitsSpec.rowWeight H C D b.val d.val (z x) (offsets n) (w x)) := by
  classical
  unfold CodingHitsSpec.rowWeight
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have hM : Measurable (fun x => CodingHitsSpec.hitPrimes H C b.val d.val (z x) i) := by
    apply measurable_finset_iff.mpr
    intro p
    simp only [CodingHitsSpec.hitPrimes, Finset.mem_filter, CodingHitsSpec.eligiblePrimes,
      Finset.mem_univ, true_and]
    exact measurable_const.and (measurableSet_setOfPred.mp
      (((ProfiniteInt.continuous_residue p.val.val).measurable.comp
        (hz.add measurable_const)) (measurableSet_singleton 0)))
  unfold CodingHitsSpec.hitWeight
  refine measurable_from_pieces _ (fun S x => CodingHitsSpec.markAverage D (w x) S)
    (fun S => (fun x => CodingHitsSpec.hitPrimes H C b.val d.val (z x) i) ⁻¹' {S})
    (fun S => ?_) (fun S => hM (measurableSet_singleton S)) (fun x => ⟨_, rfl⟩) ?_
  · unfold CodingHitsSpec.markAverage
    split
    · exact measurable_const
    · exact (Finset.measurable_sum _ fun p _ =>
        (measurable_const.ite (measurableSet_lt measurable_const ((measurable_pi_apply p).comp hw))
          measurable_const).div_const _).div_const _
  · intro S x hx
    change CodingHitsSpec.hitPrimes H C b.val d.val (z x) i = S at hx
    rw [hx]

private theorem selectionWeight_le (P : PrefixModel Ω) {H : ℕ} {C D : ℝ}
    (hθ : 0 < markProbability H D) (w : Marks H C) (b d : ℕ+) (n : ℕ) (y : Ω) :
    selectionWeight P H C D w b d n y ≤ (max 1 (markProbability H D)⁻¹) ^ (offsets n).card := by
  classical
  let θ := markProbability H D
  unfold selectionWeight CodingHitsSpec.rowWeight
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro i hi
    unfold CodingHitsSpec.hitWeight CodingHitsSpec.markAverage
    split
    · exact zero_le_one
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (by split <;> norm_num)
        hθ.le) (Nat.cast_nonneg _)
  · intro i hi
    unfold CodingHitsSpec.hitWeight CodingHitsSpec.markAverage
    split
    · exact le_max_left _ _
    · rename_i hs
      have hc : 0 < ((CodingHitsSpec.hitPrimes H C b.val d.val (P.z y) i).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
      apply (div_le_iff₀ hc).mpr
      calc
        _ ≤ ∑ _ ∈ CodingHitsSpec.hitPrimes H C b.val d.val (P.z y) i, θ⁻¹ := by
          exact Finset.sum_le_sum fun p _ => by
            split <;> simp [θ, one_div, inv_nonneg.mpr hθ.le]
        _ = θ⁻¹ * ((CodingHitsSpec.hitPrimes H C b.val d.val (P.z y) i).card : ℝ) := by
          simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le

theorem weightedResidual : weightedResidualStatement := by
  classical
  intro Ω mΩ P O primes π c F₀ η M₀ n Y hπ hp hρ hY hb hn herr C D hD hCD
  let ρ := CodingWeightSpec.weight π c
  have hzero : 0 ∈ offsets n := Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hn⟩
  filter_upwards [CodingBins.validDraws C D hD hCD,
    CodingBins.separatedPrimes C D hD hCD primes,
    CodingOverlap.unbiasedWeights (offsets n) hzero C D hD hCD,
    (show ∀ᶠ H : ℕ in atTop, 1 < logHeight H from
      logHeight_atTop.eventually_gt_atTop 1),
    eventually_ge_atTop ⌈F₀⌉₊] with H hdraw hsep hmean hlog hH
  intro b hb'
  let μ := seedLaw P
  let L := initial P H
  let _ : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability _ _
  letI : IsProbabilityMeasure (auxiliaryLaw H) := hdraw.2.2.2.2.2.1
  letI : IsProbabilityMeasure (singleMarkLaw H D) := hdraw.2.2.2.2.2.2.1
  letI : IsProbabilityMeasure (marksLaw H C D) := by unfold marksLaw; infer_instance
  letI : IsProbabilityMeasure offsetLaw := ⟨by simp [offsetLaw, Real.volume_Ico]⟩
  let r := fun (i : Fin n) x => |word O n x i - Y x i| ^ 2
  let q := fun (i : Fin n) x => ρ (P.z x + (i.val : ProfiniteInt))
  let B := fun x => ∑ i : Fin n, q i x * μ[r i | L] x
  have hL : L ≤ P.toPrefixData.completedSpace := CodingModel.information_le_completed _ _
  have hqm (i) : Measurable[L] (q i) := by
    simpa only [q, Int.cast_natCast] using measurable_seedWeight π c hπ H
      (fun p hp' => (hp p hp').trans ((Nat.le_ceil F₀).trans (by exact_mod_cast hH))) i.val P
  have hrm (i : Fin n) : Measurable[P.toPrefixData.completedSpace] (r i) := by
    have hm : Measurable[P.toPrefixData.completedSpace]
        (fun x => word O n x i - Y x i) :=
      (CodingObservable.letter_properties O (i.val : ℤ)).1.measurable'.sub
        ((measurable_pi_apply i).comp hY)
    simpa only [r, sq_abs] using hm.pow_const 2
  have hrb (i : Fin n) (x : Ω) : ‖r i x‖ ≤ 4 := by
    have hv := (CodingObservable.letter_properties O (i.val : ℤ)).2.2 x
    have h := (abs_sub (word O n x i) (Y x i)).trans (add_le_add hv (hb x i))
    have h' : |word O n x i - Y x i| ≤ 2 := h.trans_eq (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h' 2).trans_eq (by norm_num)
  have hri (i : Fin n) : Integrable (r i) μ :=
    Integrable.of_bound (hrm i).aestronglyMeasurable 4 (Eventually.of_forall (hrb i))
  have hqri (i : Fin n) : Integrable (q i * r i) μ := by
    refine Integrable.bdd_mul (c := M₀) (hri i) ((hqm i).mono hL le_rfl).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hρ _).1]
      exact (hρ _).2
  have hpull (i : Fin n) : μ[q i * r i | L] =ᵐ[μ] q i * μ[r i | L] :=
    condExp_mul_of_stronglyMeasurable_left (hqm i).stronglyMeasurable (hqri i) (hri i)
  have hBi : Integrable B μ :=
    integrable_finsetSum _ (fun i _ => integrable_condExp.congr (hpull i))
  have hBn : 0 ≤ᵐ[μ] B := by
    have hx (i : Fin n) : 0 ≤ᵐ[μ] μ[r i | L] :=
      condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    filter_upwards [ae_all_iff.mpr hx] with x hx
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hρ _).1 (hx i)
  have hdmem : ∀ᵐ d ∂auxiliaryLaw H, d ∈ auxiliaryFactors H := by
    refine ae_iff_of_countable.mpr fun d hd => ?_
    by_contra h
    exact hd ((CodingDraws.auxiliaryLawSingleton H d).trans (ite_eq_right h))
  let A := fun x (d : ℕ) (w : Marks H C) (ξ : ℝ) =>
    if hd : 0 < d then
      let a : ℕ+ := ⟨d, hd⟩
      selectionWeight P H C D w b a n (upperSample P b a x) *
        retainedResidual O H C w b a ξ ρ Y x
    else 0
  have hθ := (markProbability_bounds hlog (show 0 ≤ D by linarith)).1
  have hcond (a : ℕ+) := conditionalResidual O H b a n Y hY hb
  have hpool : CodingVersionsSpec.PoolReadable H C :=
    fun p hp => by exact_mod_cast hsep.2.2 p (Finset.mem_union_left _ hp)
  have hDom : ∀ᵐ x ∂μ, ∀ (a : ℕ+) w ξ,
      0 ≤ A x a.val w ξ ∧ A x a.val w ξ ≤
        selectionWeight P H C D w b a n (upperSample P b a x) * B x := by
    filter_upwards [ae_all_iff.mpr hcond] with x hc
    intro a w ξ
    let y := upperSample P b a x
    have hJ (i : Fin n) (s : ℝ) := retained_bounds P H C w b a i y ξ s
    have ha i s := (hc a C w ξ i).2.1 s
    have hsum i := (hc a C w ξ i).2.2
    have hWn := selectionWeight_nonneg P hθ.le w b a n y
    have hA : A x a.val w ξ = selectionWeight P H C D w b a n y *
        retainedResidual O H C w b a ξ ρ Y x := by
      dsimp only [A]
      rw [dite_eq_left (show 0 < a.val from a.property)]
      have he : (⟨a.val, a.property⟩ : ℕ+) = a := Subtype.ext rfl
      rw [he]
    rw [hA]
    constructor
    · apply mul_nonneg hWn
      unfold retainedResidual
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ =>
        mul_nonneg (mul_nonneg (hρ _).1 (hJ i s).1) (ha i s)
    · apply mul_le_mul_of_nonneg_left _ hWn
      unfold retainedResidual B
      apply Finset.sum_le_sum
      intro i _
      let S := scoreLevels P H C w y ξ
      let J := fun s => retainedIndicator P H C w b a i y ξ s
      let gain := fun s => groupIncrement O H C w b a ξ
        (fun x => word O n x i - Y x i) x s
      change (∑ s ∈ S, q i x * J s * gain s) ≤ q i x * μ[r i | L] x
      calc
        _ = q i x * (∑ s ∈ S, J s * gain s) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (hρ _).1
          refine (Finset.sum_le_sum fun s _ => ?_).trans (hsum i)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hJ i s).2 (ha i s)
  let X := Ω × ℕ × Marks H C × ℝ
  let m : MeasurableSpace X := P.toPrefixData.completedSpace.prod inferInstance
  let F (z : X) := A z.1 z.2.1 z.2.2.1 z.2.2.2
  have hFm : Measurable[m] F := by
    let x : X → Ω := Prod.fst
    let w : X → Marks H C := fun z => z.2.2.1
    let ξ : X → ℝ := fun z => z.2.2.2
    have hx : Measurable[m, P.toPrefixData.completedSpace] x := measurable_fst
    have hd : Measurable[m] (fun z : X => z.2.1) := measurable_fst.comp measurable_snd
    have hw : Measurable[m] w := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hξ : Measurable[m] ξ := measurable_snd.comp (measurable_snd.comp measurable_snd)
    refine @measurable_from_pieces X ℝ ℕ m _ _ F (fun d z => A (x z) d (w z) (ξ z))
      (fun d => {z | z.2.1 = d}) (fun d => ?_)
      (fun d => hd (measurableSet_singleton d)) (fun z => ⟨z.2.1, rfl⟩) ?_
    · by_cases h : 0 < d
      · let a : ℕ+ := ⟨d, h⟩
        have hz : Measurable[m] (fun z => P.z (upperSample P b a (x z))) := by
          exact ((P.measurable_z.comp (P.measurable_D (b * a))).mono
            (fun _ hs => hs.nullMeasurableSet) le_rfl).comp hx
        have hWm : Measurable[m] (fun z =>
            selectionWeight P H C D (w z) b a n (upperSample P b a (x z))) :=
          measurable_selectionWeight b a n hz hw
        have hRm : Measurable[m] (fun z => retainedResidual O H C (w z) b a (ξ z) ρ Y (x z)) :=
          measurable_retainedResidual O H C b a hpool hx hw hξ ρ
            (CodingWeight.measurable_weight π c) Y
        have hf : (fun z : X => A (x z) d (w z) (ξ z)) = fun z =>
            selectionWeight P H C D (w z) b a n (upperSample P b a (x z)) *
              retainedResidual O H C (w z) b a (ξ z) ρ Y (x z) := by
          funext z
          simp only [A, dite_eq_left h, a]
        rw [hf]
        exact hWm.mul hRm
      · simpa only [A, dite_eq_right h] using (measurable_const : Measurable[m] (fun _ : X => (0 : ℝ)))
    · intro d z hz
      change z.2.1 = d at hz
      simp only [F, x, w, ξ, hz]
  let ν := (auxiliaryLaw H).prod ((marksLaw H C D).prod offsetLaw)
  let B₀ := (max 1 (markProbability H D)⁻¹) ^ (offsets n).card
  have hFi : Integrable F (@Measure.prod Ω _ P.toPrefixData.completedSpace _ μ ν) := by
    let _ : MeasurableSpace Ω := @PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P)
    refine ((hBi.const_mul B₀).comp_fst ν).mono' hFm.aestronglyMeasurable ?_
    have hbound : ∀ᵐ x ∂μ, ∀ d w ξ, ‖A x d w ξ‖ ≤ B₀ * B x := by
      filter_upwards [hBn, hDom] with x hBx hx
      intro d w ξ
      by_cases h : 0 < d
      · let a : ℕ+ := ⟨d, h⟩
        have hA : 0 ≤ A x d w ξ ∧ A x d w ξ ≤
            @selectionWeight Ω mΩ P H C D w b a n (@upperSample Ω mΩ P b a x) * B x := hx a w ξ
        rw [Real.norm_eq_abs, abs_of_nonneg hA.1]
        exact hA.2.trans (mul_le_mul_of_nonneg_right
          (@selectionWeight_le Ω mΩ P H C D hθ w b a n (@upperSample Ω mΩ P b a x)) hBx)
      · simp only [A, dite_eq_right h, norm_zero]
        exact mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hBx
    have hb' : ∀ᵐ z ∂μ.prod ν, ∀ d w ξ, ‖A z.1 d w ξ‖ ≤ B₀ * B z.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hbound
    exact hb'.mono fun z hz => hz z.2.1 z.2.2.1 z.2.2.2
  have hFi' : Integrable (fun x => ∫ d, ∫ w, ∫ ξ, A x d w ξ ∂offsetLaw
      ∂marksLaw H C D ∂auxiliaryLaw H) μ := by
    let _ : MeasurableSpace Ω := @PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P)
    refine hFi.integral_prod_left.congr ?_
    filter_upwards [hFi.prod_right_ae] with x hx
    rw [integral_prod _ hx]
    apply integral_congr_ae
    filter_upwards [hx.prod_right_ae] with d hd
    exact integral_prod _ hd
  have hpoint : ∀ᵐ x ∂μ, 0 ≤ (∫ d, ∫ w, ∫ ξ, A x d w ξ ∂offsetLaw
      ∂marksLaw H C D ∂auxiliaryLaw H) ∧
      (∫ d, ∫ w, ∫ ξ, A x d w ξ ∂offsetLaw ∂marksLaw H C D ∂auxiliaryLaw H) ≤ B x := by
    filter_upwards [hDom] with x hx
    have hd (d : ℕ) (hmem : d ∈ auxiliaryFactors H) :
        0 ≤ (∫ w, ∫ ξ, A x d w ξ ∂offsetLaw ∂marksLaw H C D) ∧
        (∫ w, ∫ ξ, A x d w ξ ∂offsetLaw ∂marksLaw H C D) ≤ B x := by
      let a : ℕ+ := ⟨d, auxiliaryFactor_pos hmem⟩
      let y := upperSample P b a x
      let W := fun w => selectionWeight P H C D w b a n y
      have hW : ∫ w, W w ∂marksLaw H C D = 1 := (hmean b.val d hb' hmem (P.z y)).2
      have hWi : Integrable W (marksLaw H C D) := by
        by_contra hi
        rw [integral_undef hi] at hW
        exact zero_ne_one hW
      have hξ (w ξ) : 0 ≤ A x d w ξ ∧ A x d w ξ ≤ W w * B x := hx a w ξ
      have hξi w : (∫ ξ, A x d w ξ ∂offsetLaw) ≤ W w * B x := by
        simpa using integral_mono_of_nonneg (μ := offsetLaw)
          (Eventually.of_forall fun ξ => (hξ w ξ).1) (integrable_const (W w * B x))
          (Eventually.of_forall fun ξ => (hξ w ξ).2)
      have hξn w : 0 ≤ ∫ ξ, A x d w ξ ∂offsetLaw :=
        integral_nonneg fun ξ => (hξ w ξ).1
      refine ⟨integral_nonneg hξn, ?_⟩
      have hh := integral_mono_of_nonneg (Eventually.of_forall hξn)
        (hWi.mul_const (B x)) (Eventually.of_forall hξi)
      rwa [integral_mul_const, hW, one_mul] at hh
    refine ⟨integral_nonneg_of_ae (hdmem.mono fun d hm => (hd d hm).1), ?_⟩
    simpa using integral_mono_of_nonneg (hdmem.mono fun d hm => (hd d hm).1)
      (integrable_const (B x)) (hdmem.mono fun d hm => (hd d hm).2)
  refine (integral_mono_ae hFi' hBi
    (hpoint.mono fun _ h => h.2)).trans ?_
  change (∫ x, ∑ i : Fin n, (q i * μ[r i | L]) x ∂μ) ≤ _
  rw [integral_finsetSum _ (fun i _ => integrable_condExp.congr (hpull i))]
  calc
    _ = ∑ i : Fin n, ∫ x, (q i * r i) x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_congr_ae (hpull i), integral_condExp hL]
    _ = ∑ i : Fin n, P.toPrefixData.expectation unitCutoff (q i * r i) := by
      exact Finset.sum_congr rfl fun i _ =>
        integral_completedPrefix P unitCutoff (((hqm i).mono hL le_rfl).mul (hrm i))
    _ ≤ (n : ℝ) * η := by
      rw [mul_comm]
      apply (div_le_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn)).mp
      exact herr

open private prefixCompletion prefixCompletion_apply prefixCompletion_probability
  reference_condExp_prefix referenceProbability letter_memLp
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private condExp_smul_compare from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
open private phase_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

private theorem ae_completedPrefix (P : PrefixModel Ω) (t : Cutoff) {p : Ω → Prop}
    (h : ∀ᵐ x ∂P.M t, p x) : ∀ᵐ x ∂completedPrefix P.toPrefixData t, p x := by
  rw [ae_iff] at h ⊢
  let A := {x | ¬ p x}
  have hm := measurableSet_toMeasurable (P.M t) A
  apply le_antisymm _ bot_le
  calc
    _ ≤ completedPrefix P.toPrefixData t (toMeasurable (P.M t) A) :=
      measure_mono (subset_toMeasurable _ _)
    _ = 0 := by rw [CodingSeed.completedPrefix_apply _ _ hm.nullMeasurableSet,
      measure_toMeasurable, h]

private theorem prefixCompletion_ac (P : PrefixModel Ω) (t : Cutoff) :
    prefixCompletion P t ≪ CodingVersionsSpec.reference P := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h
  rw [prefixCompletion_apply P t A hA]
  exact CodingModel.prefix_absolutelyContinuous _ _ h

private theorem completed_dilation (P : PrefixModel Ω) (a : ℕ+) :
    let Q := P.toPrefixData
    @MeasurePreserving Ω Ω Q.completedSpace Q.completedSpace (P.D a)
      (seedLaw P) (cond (prefixCompletion P (scaleCutoff a unitCutoff)) (Q.phase a)) := by
  dsimp only
  let Q := P.toPrefixData
  let k := scaleCutoff a unitCutoff
  let E := Q.phase a
  have hm : Measurable[Q.completedSpace, Q.completedSpace] (P.D a) :=
    fun _ h => NullMeasurableSet.preimage h (CodingObservable.dilation_nonsingular P a)
  change @MeasurePreserving Ω Ω Q.completedSpace Q.completedSpace (P.D a)
    (seedLaw P) (@cond Ω Q.completedSpace (prefixCompletion P k) E)
  refine @MeasurePreserving.mk Ω Ω Q.completedSpace Q.completedSpace (P.D a) _ _ hm ?_
  apply @Measure.ext Ω Q.completedSpace
  intro A hA
  rw [Measure.map_apply hm hA, CodingSeed.completedPrefix_apply _ _ (hm hA)]
  have hE : MeasurableSet[Q.completedSpace] E :=
    (CodingModel.measurable_phase Q a).nullMeasurableSet
  have hE' : MeasurableSet E := CodingModel.measurable_phase Q a
  have hAr : NullMeasurableSet A (P.M k) :=
    NullMeasurableSet.mono_ac hA (CodingModel.prefix_absolutelyContinuous Q k)
  have hAr' : NullMeasurableSet A (Measure.map (P.D a) (P.M unitCutoff)) := by
    rw [P.dilation_law a]
    exact hAr.mono_ac cond_absolutelyContinuous
  have hh := Measure.map_apply₀ (μ := P.M unitCutoff) (P.measurable_D a).aemeasurable hAr'
  rw [P.dilation_law a] at hh
  rw [← hh]
  simp only [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply hA, Measure.restrict_apply' hE',
    prefixCompletion_apply P k E hE, prefixCompletion_apply P k _ (hA.inter hE)]

private theorem phase_condExp_reference (P : PrefixModel Ω) (a : ℕ+) (K : MeasurableSpace Ω)
    (hI : @PrefixData.invariant Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P) ≤ K)
    (hK : K ≤ @PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P))
    (hE : MeasurableSet[K] (@PrefixData.phase Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P) a))
    {f : Ω → ℝ} (hm : @Measurable Ω ℝ (@PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P)) _ f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ x ∂@CodingVersionsSpec.reference Ω mΩ P, |f x| ≤ B) :
    let Q := @PrefixModel.toPrefixData Ω mΩ P
    let ν := cond (@prefixCompletion Ω mΩ P (scaleCutoff a unitCutoff)) (@PrefixData.phase Ω mΩ Q a)
    (@CodingVersionsSpec.reference Ω mΩ P)[f | K] =ᵐ[ν] ν[f | K] := by
  let _ : MeasurableSpace Ω := mΩ
  let Q := (@PrefixModel.toPrefixData Ω mΩ P)
  let ref := CodingVersionsSpec.reference P
  let t := scaleCutoff a unitCutoff
  let τ := prefixCompletion P t
  let E := Q.phase a
  let ν := cond τ E
  have htref : τ ≪ ref := prefixCompletion_ac P t
  have hνref : ν ≪ τ := cond_absolutelyContinuous
  let g (x : Ω) := max (-B) (min B (f x))
  have hgm : Measurable[Q.completedSpace] g := measurable_const.max (measurable_const.min hm)
  have hgb (x) : |g x| ≤ B := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgf : g =ᵐ[ref] f := hb.mono fun x hx =>
    by simp [g, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
  have h1 := reference_condExp_prefix P K hI hK hgm hB hgb t
  have hmeas (μ : @Measure Ω Q.completedSpace) :
      Measurable[Q.completedSpace] (μ[g | K]) :=
    stronglyMeasurable_condExp.measurable.mono hK le_rfl
  have h2 : ref[g | K] =ᵐ[τ] τ[g | K] :=
    (prefixCompletion_ae_iff P t (measurableSet_eq_fun (hmeas ref) (hmeas τ))).mpr h1
  letI : IsProbabilityMeasure τ := prefixCompletion_probability P t
  have hgint : Integrable g τ :=
    Integrable.of_bound hgm.aestronglyMeasurable B (Eventually.of_forall hgb)
  have hscale : (τ E)⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top, prefixCompletion_apply P t E (hK _ hE), phase_mass Q a t]
    exact (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top a.val)).ne'
  have h3 : τ[g | K] =ᵐ[ν] (τ.restrict E)[g | K] :=
    (show ν ≪ τ.restrict E from Measure.smul_absolutelyContinuous).ae_le (condExp_restrict_ae_eq_restrict hK hE hgint).symm
  have h4 : (τ.restrict E)[g | K] =ᵐ[ν] ν[g | K] :=
    condExp_smul_compare hK (τ.restrict E) _ hscale hgint.restrict
  have h2' : ref[g | K] =ᵐ[ν] τ[g | K] := hνref.ae_le h2
  have hgf' : g =ᵐ[ν] f := (hνref.trans htref).ae_le hgf
  have h0 : ref[f | K] =ᵐ[ν] ref[g | K] := (hνref.trans htref).ae_le (condExp_congr_ae hgf.symm)
  exact h0.trans (h2'.trans (h3.trans (h4.trans (condExp_congr_ae hgf'))))

theorem incrementIdentification : incrementIdentificationStatement := by
  intro Ω mΩ P O H b d n hp
  let a := b * d
  let Q := P.toPrefixData
  let L := initial P H
  let _ : MeasurableSpace Ω := mΩ
  let μ := seedLaw P
  let τ := CodingVersionsSpec.reference P
  let ν := cond (prefixCompletion P (scaleCutoff a unitCutoff)) (Q.phase a)
  let f := upperSample P b d
  let K := lowerInformation O H b d
  let N := finiteInformation O H
  have hl : L ≤ Q.completedSpace := CodingModel.information_le_completed Q H
  have hnA (A) : N A ≤ Q.completedSpace := CodingRisk.finiteInformation_le_completed O H A
  have hkA (A) : K A ≤ Q.completedSpace := lowerInformation_le O H b d A
  have hh : @MeasurePreserving Ω Ω Q.completedSpace Q.completedSpace f μ ν := completed_dilation P a
  letI : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability _ _
  letI : IsProbabilityMeasure ν := by
    let _ : MeasurableSpace Ω := Q.completedSpace
    rw [← hh.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hh.measurable.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure τ := referenceProbability P
  have hE := (initialData P H b d hp).1
  have hread : L.comap f ≤ L :=
    (le_aeClosure Q.reference _).trans (le_of_eq (CodingTransport.dilationInformation P a H).2.1)
  have htest : L ≤ @aeClosure Ω Q.completedSpace μ (L.comap f) := by
    intro A hA
    have he := (initialData P H b d hp).2.2.1
    obtain ⟨B, hB, hAB⟩ := ((le_aeClosure (P.M unitCutoff) L).trans (le_of_eq he.symm)) A hA
    exact ⟨B, hB, ae_completedPrefix P unitCutoff hAB⟩
  have hKN (A) :
      (N A).comap f ≤ K A ∧ K A ≤ @aeClosure Ω Q.completedSpace μ ((N A).comap f) := by
    have he : (N A).comap f =
        L.comap f ⊔ ⨆ j : A, MeasurableSpace.comap (letter O j.val ∘ f) inferInstance := by
      simp only [N, finiteInformation, L, initial, MeasurableSpace.comap_sup,
        MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rw [he]
    exact ⟨sup_le_sup hread le_rfl, (@le_aeClosure Ω Q.completedSpace μ _).trans
      (@closure_sup Ω Q.completedSpace μ _ _ _ _ htest (@le_aeClosure Ω Q.completedSpace μ _))⟩
  have hνref : ν ≪ τ :=
    cond_absolutelyContinuous.trans (prefixCompletion_ac P _)
  have hpred (j : ℤ) (A : Finset ℤ) :
      (finitePrediction O H j A ∘ f) =ᵐ[μ] μ[letter O j ∘ f | K A] := by
    have ha := (CodingObservable.letter_properties O j)
    have ht : Integrable (letter O j) ν :=
      Integrable.of_bound ha.1.measurable'.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using ha.2.2 x)
    have ht' := phase_condExp_reference P a (N A) (le_sup_left.trans le_sup_left) (hnA A)
      ((show L ≤ N A from le_sup_left) _ hE) ha.1.measurable' zero_le_one (Eventually.of_forall ha.2.2)
    let _ : MeasurableSpace Ω := Q.completedSpace
    exact (hh.quasiMeasurePreserving.ae_eq_comp ht').trans
      (condExp_pullback hh (hkA A) (hnA A) (hKN A).1 (hKN A).2 ht)
  have he (j : ℤ) (A B : Finset ℤ) :
      CodingVersionsSpec.incrementEnergy O H j A B ∘ f =ᵐ[μ]
        lowerIncrement O H b d (letter O j ∘ f) A B := by
    let g (y : Ω) := (finitePrediction O H j B y - finitePrediction O H j A y) ^ 2
    have hg : Measurable[Q.completedSpace] g := by
      have h (U) : Measurable[Q.completedSpace] (finitePrediction O H j U) :=
        stronglyMeasurable_condExp.measurable.mono (hnA U) le_rfl
      exact ((h B).sub (h A)).pow_const 2
    have hgb : ∀ᵐ y ∂τ, |g y| ≤ 4 := by
      filter_upwards [condExp_abs_bound (μ := τ) (m := N A) zero_le_one
          (Eventually.of_forall (CodingObservable.letter_properties O j).2.2),
        condExp_abs_bound (μ := τ) (m := N B) zero_le_one
          (Eventually.of_forall (CodingObservable.letter_properties O j).2.2)] with y ha hb
      change |(finitePrediction O H j B y - finitePrediction O H j A y)^2| ≤ 4
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have ht := (abs_sub (finitePrediction O H j B y) (finitePrediction O H j A y)).trans
        (add_le_add hb ha)
      simpa only [show (1 + 1 : ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hgb' : ∀ᵐ y ∂ν, |g y| ≤ 4 := hνref.ae_le hgb
    have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 4
      (hgb'.mono fun _ hx => by simpa only [Real.norm_eq_abs] using hx)
    have he' := phase_condExp_reference P a L le_sup_left hl hE hg (by norm_num) hgb
    let _ : MeasurableSpace Ω := Q.completedSpace
    exact (hh.quasiMeasurePreserving.ae_eq_comp he').trans
      ((condExp_pullback hh hl hl hread htest hgi).trans
        (condExp_congr_ae (by
          filter_upwards [hpred j A, hpred j B] with x ha hb
          change (@finitePrediction Ω mΩ P O H j B (f x) -
            @finitePrediction Ω mΩ P O H j A (f x)) ^ 2 = _
          simpa only [Function.comp_apply] using congrArg₂ (fun p q : ℝ => (p - q)^2) hb ha)))
  have signEnergy (i : Fin n) (A B : Finset ℤ) :
      lowerIncrement O H b d
        (letter O ((i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ)) ∘ f) A B =ᵐ[μ]
        lowerIncrement O H b d (fun x => word O n x i) A B := by
    let v := fun x => word O n x i
    let j := (i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ)
    have hsign : (letter O j ∘ f) =ᵐ[μ] O.χ a • v :=
      ae_completedPrefix P _ ((CodingSelections.target_letter O b d n).mono fun x hx => hx i)
    have h (U : Finset ℤ) :
        μ[letter O j ∘ f | K U] =ᵐ[μ] O.χ a • μ[v | K U] :=
      (condExp_congr_ae hsign).trans (condExp_smul (O.χ a) v (K U))
    unfold lowerIncrement
    apply condExp_congr_ae
    filter_upwards [h A, h B] with x ha hb
    change (μ[letter O j ∘ f | K B] x - μ[letter O j ∘ f | K A] x)^2 =
      (μ[v | K B] x - μ[v | K A] x)^2
    simp only [ha, hb, Pi.smul_apply, smul_eq_mul]
    rcases O.sign a with ht | ht <;> rw [ht] <;> ring
  have hdrop := (CodingObservable.dilation_nonsingular P a).ae
    (CodingVersions.groupDrops O H)
  filter_upwards [ae_completedPrefix P unitCutoff
      ((CodingModel.prefix_absolutelyContinuous Q unitCutoff).ae_le hdrop),
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun A => ae_all_iff.mpr (he j A),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun A => ae_all_iff.mpr (signEnergy i A)]
    with x hd he hs
  intro C w ξ s i
  exact ((hd C w ξ).2.2.1 _ _).trans ((he _ _ _).trans (hs i _ _))

open private auxiliary_product prime_dvd_product from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap

/-- In the prime-pool regime all prime divisors of the multiplier are readable
at the scale used for the prediction. -/
theorem eventually_smooth_multiplier (C D : ℝ) (hD : 1 < D) (hCD : D + 20 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ b d : ℕ+, AdmissibleMultiplier H C b.val →
      d.val ∈ auxiliaryFactors H →
      ∀ p : Nat.Primes, p.val ∣ (b * d).val → (p.val : ℝ) ≤ H := by
  filter_upwards [CodingBins.separatedPrimes C D hD hCD ∅] with H hH
  intro b d hb hd p hp
  have hfac : p.val ∣ b.val ∨ p.val ∣ d.val := p.property.dvd_mul.mp hp
  apply Nat.cast_le.mpr
  apply hH.2.2 p
  cases hfac with
  | inl h =>
    obtain ⟨j, _, steps, he⟩ := hb
    rw [← he] at h
    obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp p.property).dvd_finsetProd_iff _).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq p.property (steps i).val.property).mp hi
    exact Finset.mem_union_left _ ((Subtype.ext eq : p = (steps i).val) ▸ (steps i).property)
  | inr h =>
    obtain ⟨S, hS, _, hprod⟩ := auxiliary_product hd
    rw [← hprod] at h
    exact Finset.mem_union_right _ (hS (prime_dvd_product.mp h))

end
end OrdinaryV89.CodingResidual
