import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSelections
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRisk
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingHits

open MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.CodingSelections

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingHitsSpec
open CodingSelectionsSpec

noncomputable section

abbrev sampleLaw : sampleLawType := @CodingSelectionsSpec.sampleLaw
abbrev upperSample : upperSampleType := @CodingSelectionsSpec.upperSample
abbrev offsets : offsetsType := CodingSelectionsSpec.offsets
abbrev lowerWeight : lowerWeightType := @CodingSelectionsSpec.lowerWeight
abbrev targetDrop : targetDropType := @CodingSelectionsSpec.targetDrop
abbrev HitsGroup : HitsGroupType := @CodingSelectionsSpec.HitsGroup
abbrev hitIndicator : hitIndicatorType := @CodingSelectionsSpec.hitIndicator
abbrev Retained : RetainedType := @CodingSelectionsSpec.Retained
abbrev retainedIndicator : retainedIndicatorType := @CodingSelectionsSpec.retainedIndicator
abbrev targetEnergy : targetEnergyType := @CodingSelectionsSpec.targetEnergy
abbrev originEnergy : originEnergyType := @CodingSelectionsSpec.originEnergy
abbrev selectionWeight : selectionWeightType := @CodingSelectionsSpec.selectionWeight

theorem targetEnergy_zero : targetEnergyZeroStatement := by
  intro Ω mΩ P O H C₀ w b d n i y ξ hi
  have hzero := CodingHits.hitPrimesZero H C₀ b.val d.val (P.z y)
  simp only [CodingSelectionsSpec.targetEnergy, CodingSelectionsSpec.originEnergy,
    CodingSelectionsSpec.targetDrop, CodingSelectionsSpec.hitIndicator,
    CodingSelectionsSpec.HitsGroup, hi, Nat.cast_zero, zero_mul, hzero]

theorem retained_unique : retainedUniqueStatement := by
  classical
  intro Ω mΩ P H C₀ w b d n y ξ s
  change (∃ i : Fin n, HitsGroup P H C₀ w b d i y ξ s) ↔
    ∃! i : Fin n, Retained P H C₀ w b d i y ξ s
  constructor
  · rintro ⟨i, hi⟩
    let candidates := Finset.univ.filter fun j : Fin n => HitsGroup P H C₀ w b d j y ξ s
    have hmem (j : Fin n) : j ∈ candidates ↔ HitsGroup P H C₀ w b d j y ξ s := by
      simp [candidates]
    let hne : candidates.Nonempty := ⟨i, (hmem i).2 hi⟩
    let first := candidates.min' hne
    have hfirst := (hmem first).1 (candidates.min'_mem hne)
    refine ⟨first, ⟨hfirst, ?_⟩, ?_⟩
    · exact fun j hj hhit => (not_lt_of_ge (candidates.min'_le j ((hmem j).2 hhit))) hj
    · intro j hj
      exact le_antisymm (le_of_not_gt fun h => hj.2 first h hfirst)
        (candidates.min'_le j ((hmem j).2 hj.1))
  · rintro ⟨i, hi, _⟩
    exact ⟨i, hi.1⟩

private theorem shift_natCast {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (i : ℕ) :
    shift P (i : ℤ) = (P.S : Ω → Ω)^[i] := by
  unfold shift
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  rfl

theorem target_letter : targetLetterStatement := by
  intro Ω mΩ P O b d n
  let a := b * d
  let t : Cutoff := ⟨1, zero_lt_one⟩
  have hbase := (CodingObservable.dilation_identities O).2 t
  have hshift (i : Fin n) : ∀ᵐ x ∂P.M t,
      O.V (P.D a (shift P (i.val : ℤ) x)) = O.χ a * O.V (shift P (i.val : ℤ) x) := by
    filter_upwards [((CodingObservable.shift_preserves P (i.val : ℤ)).1 t).quasiMeasurePreserving.ae hbase] with x hx
    exact hx a
  filter_upwards [ae_all_iff.mpr hshift] with x hx i
  have hs : Function.Semiconj (P.D a) (P.S : Ω → Ω) ((P.S : Ω → Ω)^[a.val]) :=
    fun y => congrFun (P.dilate_shift a) y
  have hcomm := (hs.iterate_right i.val) x
  rw [← Function.iterate_mul] at hcomm
  have hindex : (i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ) = ((a.val * i.val : ℕ) : ℤ) := by
    simp [a, mul_assoc, mul_comm]
  change O.V (shift P _ (P.D a x)) = O.χ a * O.V (shift P (i.val : ℤ) x)
  rw [hindex, shift_natCast, ← hcomm, ← shift_natCast]
  exact hx i


section InitialInformation

variable {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ)

local notation "ℒ" => P.toPrefixData.lowPrimeInformation (H : ℝ)

private theorem initial_measurable_u : Measurable[ℒ] P.u := by
  intro s hs
  apply (le_sup_left : P.toPrefixData.invariant ≤ ℒ)
  exact ⟨(P.measurable_u hs).nullMeasurableSet, Filter.Eventually.of_forall fun y => by simp [P.shift_u]⟩

private theorem initial_measurable_coordinate (p : Nat.Primes) (hp : p.val ≤ H) :
    Measurable[ℒ] (fun y => P.z y p) := by
  let j : {p : Nat.Primes // (p.val : ℝ) ≤ (H : ℝ)} := ⟨p, by exact_mod_cast hp⟩
  exact (comap_measurable (fun y => P.z y p)).mono
    ((le_iSup (fun q : {p : Nat.Primes // (p.val : ℝ) ≤ (H : ℝ)} =>
      MeasurableSpace.comap (fun y => P.z y q.val) inferInstance) j).trans le_sup_right)
    le_rfl

private theorem residue_eq_of_coordinate_eq (p : Nat.Primes) {z z' : ProfiniteInt}
    (h : z p = z' p) : ProfiniteInt.residue p.val z = ProfiniteInt.residue p.val z' := by
  apply (ProfiniteInt.crt p.val).injective
  ext r
  simp only [ProfiniteInt.crt_apply, ProfiniteInt.residue_primePower p.val z r,
    ProfiniteInt.residue_primePower p.val z' r]
  have hr : ProfiniteInt.primeIndex r = p := by
    apply Subtype.ext
    exact (Nat.dvd_prime p.property).mp (Nat.dvd_of_mem_primeFactors r.property) |>.resolve_left
      (Nat.prime_of_mem_primeFactors r.property).ne_one
  have he (q : Nat.Primes) (hq : q = p) : z q = z' q := by
    subst q
    exact h
  exact congrArg (LocalUniformity.Compatible.residue _ _) (he _ hr)

private theorem initial_measurableSet_divides (p : Nat.Primes) (hp : p.val ≤ H)
    (k : ℤ) : MeasurableSet[ℒ] {y | ProfiniteInt.Divides p.val (P.z y + (k : ProfiniteInt))} := by
  classical
  let visible (y : Ω) : ProfiniteInt := fun q => if q.val ≤ H then P.z y q else 0
  have hm : Measurable[ℒ] visible := by
    refine @Measurable.of_eval Ω Nat.Primes PrimeIntegers ℒ _ visible ?_
    intro q
    by_cases hq : q.val ≤ H
    · simpa [visible, hq] using initial_measurable_coordinate P H q hq
    · simp [visible, hq]
  have hk : Measurable[ℒ] (fun _ : Ω => (k : ProfiniteInt)) := measurable_const
  have hres := (ProfiniteInt.continuous_residue p.val).measurable.comp (hm.add hk)
  convert hres (measurableSet_singleton (0 : ZMod p.val)) using 1
  ext y
  change ProfiniteInt.residue p.val (P.z y + (k : ProfiniteInt)) = 0 ↔
    ProfiniteInt.residue p.val (visible y + (k : ProfiniteInt)) = 0
  have he : (P.z y + (k : ProfiniteInt)) p = (visible y + (k : ProfiniteInt)) p := by
    change P.z y p + (k : ProfiniteInt) p = visible y p + (k : ProfiniteInt) p
    simp [visible, hp]
  rw [residue_eq_of_coordinate_eq p he]

private theorem measurable_localValuation (p : Nat.Primes) :
    Measurable (fun z : PrimeIntegers p => z.valuation) := by
  apply measurable_to_countable'
  intro n
  have hge (k : ℕ) : MeasurableSet {z : PrimeIntegers p | k ≤ z.valuation} := by
    by_cases h : k = 0
    · simp [h]
    have heq : {z : PrimeIntegers p | k ≤ z.valuation} =
        {z : PrimeIntegers p | ‖z‖ ≤ (p.val : ℝ) ^ (- (k : ℤ))} \ {0} := by
      ext z
      by_cases hz : z = 0
      · subst z
        simp [PadicInt.valuation_zero, h]
      · simpa [hz] using (PadicInt.norm_le_pow_iff_le_valuation z hz k).symm
    rw [heq]
    exact (measurableSet_le measurable_norm measurable_const).diff (measurableSet_singleton 0)
  convert (hge n).diff (hge (n + 1)) using 1
  ext z
  change z.valuation = n ↔ n ≤ z.valuation ∧ ¬ n + 1 ≤ z.valuation
  omega

private theorem initial_measurable_score (C₀ : ℝ) (w : Marks H C₀)
    (hpool : ∀ p ∈ pool H C₀, p.val ≤ H) (j : ℤ) :
    Measurable[ℒ] (fun y => positionScore P H C₀ w y j) := by
  classical
  unfold positionScore CodingDrawsSpec.score
  apply Finset.measurable_sum
  intro p _
  have hp := hpool p.val p.property
  have hz := (initial_measurable_coordinate P H p.val hp).add
    (measurable_const : Measurable[ℒ] fun _ : Ω => (j : ProfiniteInt) p.val)
  exact (measurable_const.ite (initial_measurableSet_divides P H p.val hp j)
    measurable_const).add
      ((measurable_of_countable (fun k : ℕ => ((k - 1 : ℕ) : ℝ))).comp
        ((measurable_localValuation p.val).comp hz))

private theorem initial_measurableSet_scoreGroup (C₀ : ℝ) (w : Marks H C₀)
    (hpool : ∀ p ∈ pool H C₀, p.val ≤ H) (ξ : ℝ) {s : Ω → ℝ} (hs : Measurable[ℒ] s)
    (j : ℤ) : MeasurableSet[ℒ] {y | j ∈ scoreGroup P H C₀ w y ξ (s y)} := by
  have ht : Measurable[ℒ] (fun y => (H : ℝ) * P.u y) :=
    measurable_const.mul (initial_measurable_u P H)
  have hleft : Measurable[ℒ] (fun y => -((H : ℝ) * P.u y) * ξ) :=
    ht.neg.mul measurable_const
  have hright : Measurable[ℒ] (fun y => (H : ℝ) * P.u y * (1 - ξ)) :=
    ht.mul measurable_const
  have hmem (y : Ω) := CodingRisk.mem_window P H y ξ j
  simp only [scoreGroup, Finset.mem_filter, hmem, Set.ofPred_and]
  exact ((measurableSet_le hleft measurable_const).inter
    (measurableSet_lt measurable_const hright)).inter
      (measurableSet_eq_fun (initial_measurable_score P H C₀ w hpool j) hs)

private theorem mem_groupPrimes_iff (C₀ : ℝ) (w : Marks H C₀) (y : Ω) (ξ s : ℝ)
    (p : pool H C₀) :
    p ∈ groupPrimes P H C₀ w y ξ s ↔
      ∃ j ∈ scoreGroup P H C₀ w y ξ s,
        (∀ k < j, k ∉ scoreGroup P H C₀ w y ξ s) ∧
        0 < w p ∧ ProfiniteInt.Divides p.val.val (P.z y + (j : ProfiniteInt)) := by
  classical
  unfold groupPrimes
  split
  · rename_i h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hm
      exact ⟨_, Finset.min'_mem _ h, fun k hk hm =>
        (not_lt_of_ge (Finset.min'_le _ _ hm)) hk, hm⟩
    · rintro ⟨j, hj, hmin, hm⟩
      have he : (scoreGroup P H C₀ w y ξ s).min' h = j :=
        le_antisymm (Finset.min'_le _ _ hj)
          (le_of_not_gt fun hlt => hmin _ hlt (Finset.min'_mem _ h))
      simpa [he] using hm
  · rename_i h
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨j, hj, _⟩
    exact h ⟨j, hj⟩

private theorem initial_measurableSet_groupPrimes (C₀ : ℝ) (w : Marks H C₀)
    (hpool : ∀ p ∈ pool H C₀, p.val ≤ H) (ξ : ℝ) {s : Ω → ℝ} (hs : Measurable[ℒ] s)
    (p : pool H C₀) : MeasurableSet[ℒ] {y | p ∈ groupPrimes P H C₀ w y ξ (s y)} := by
  have hg := initial_measurableSet_scoreGroup P H C₀ w hpool ξ hs
  simp only [mem_groupPrimes_iff P H, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  exact MeasurableSet.iUnion fun j =>
    (hg j).inter ((MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ : k < j => (hg k).compl).inter
        ((MeasurableSet.const _).inter
          (initial_measurableSet_divides P H p.val (hpool p.val p.property) (j : ℤ))))

private theorem initial_measurableSet_hitsGroup (C₀ : ℝ) (w : Marks H C₀)
    (hpool : ∀ p ∈ pool H C₀, p.val ≤ H) (b d : ℕ+) {n : ℕ} (i : Fin n)
    (ξ : ℝ) {s : Ω → ℝ} (hs : Measurable[ℒ] s) :
    MeasurableSet[ℒ] {y | HitsGroup P H C₀ w b d i y ξ (s y)} := by
  have hmem (y : Ω) (p : pool H C₀) :=
    CodingHits.memHitPrimes H C₀ b.val d.val (P.z y) (i.val : ℤ) p
  simp only [CodingSelectionsSpec.HitsGroup, Finset.Nonempty, Finset.mem_inter,
    hmem, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun p =>
    (initial_measurableSet_groupPrimes P H C₀ w hpool ξ hs p).inter
      ((MeasurableSet.const _).inter (initial_measurableSet_divides P H p.val
        (hpool p.val p.property) _))

/-- The indicator remains readable when the score level is itself chosen from
the initial information. -/
theorem measurable_retainedIndicator_at_level (C₀ : ℝ) (w : Marks H C₀)
    (hpool : ∀ p ∈ pool H C₀, p.val ≤ H) (b d : ℕ+) {n : ℕ} (i : Fin n)
    (ξ : ℝ) {s : Ω → ℝ} (hs : Measurable[ℒ] s) :
    Measurable[ℒ] (fun y => retainedIndicator P H C₀ w b d i y ξ (s y)) := by
  unfold retainedIndicator CodingSelectionsSpec.retainedIndicator
  apply Measurable.ite _ measurable_const measurable_const
  have hh (j : Fin n) := initial_measurableSet_hitsGroup P H C₀ w hpool b d j ξ hs
  simp only [CodingSelectionsSpec.Retained, Set.ofPred_and, Set.ofPred_forall]
  exact (hh i).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ : j < i => (hh j).compl)

end InitialInformation

theorem measurable_retainedIndicator : retainedMeasurableStatement := by
  intro Ω mΩ P H C₀ w b d n i ξ s hpool
  exact measurable_retainedIndicator_at_level P H C₀ w hpool b d i ξ measurable_const

end
end OrdinaryV89.CodingSelections
