import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingEnergy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCollisions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScale
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingChainCharge
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingResidual
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCenterEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCollisions
open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingEnergy

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingDrawsSpec
  CodingRiskSpec CodingSelectionsSpec CodingCenterEnergySpec CodingCollisionsSpec
  CodingScaleSpec CodingEnergySpec
open CodingPosteriorSpec (positiveScale)
open CodingHitsSpec (PoolPrime originWeight)

noncomputable section

universe v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Each unretained hit at a level has an earlier target which also hits. -/
private theorem hitIndicator_le_retained_add_collisions {Ω : Type v} [MeasurableSpace Ω]
    (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (w : Marks H C) (b d : ℕ+)
    {n : ℕ} (i : Fin n) (y : Ω) (ξ s : ℝ) :
    hitIndicator P H C w b d i y ξ s ≤
      retainedIndicator P H C w b d i y ξ s +
        ∑ k ∈ Finset.univ.erase i,
          hitIndicator P H C w b d i y ξ s * hitIndicator P H C w b d k y ξ s := by
  classical
  let hit := fun (k : Fin n) => HitsGroup P H C w b d k y ξ s
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i,
      hitIndicator P H C w b d i y ξ s * hitIndicator P H C w b d k y ξ s :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by unfold hitIndicator; split_ifs <;> norm_num)
      (by unfold hitIndicator; split_ifs <;> norm_num)
  by_cases hi : HitsGroup P H C w b d i y ξ s
  · by_cases hfirst : ∀ k : Fin n, k < i → ¬ hit k
    · have hr : Retained P H C w b d i y ξ s := ⟨hi, hfirst⟩
      simpa only [hitIndicator, ite_eq_left hi, retainedIndicator, ite_eq_left hr, le_add_iff_nonneg_right]
        using hsum
    · push Not at hfirst
      obtain ⟨k, hki, hk⟩ := hfirst
      have hr : ¬ Retained P H C w b d i y ξ s := fun h => h.2 k hki hk
      simp only [hitIndicator, ite_eq_left hi, retainedIndicator, ite_eq_right hr, zero_add]
      calc
        (1 : ℝ) = 1 * (if hit k then 1 else 0) := by simp [hk]
        _ ≤ _ := Finset.single_le_sum (f := fun k => (1 : ℝ) *
          (if hit k then 1 else 0)) (fun j _ => by split_ifs <;> norm_num)
          (Finset.mem_erase.mpr ⟨ne_of_lt hki, Finset.mem_univ _⟩)
  · have hr : ¬ Retained P H C w b d i y ξ s := fun h => hi h.1
    simp [hitIndicator, retainedIndicator, show ¬ HitsGroup P H C w b d i y ξ s from hi, hr]

private theorem measure_heq {X : Type*} {m m' : MeasurableSpace X}
    (h : m = m') {μ : @Measure X m} {ν : @Measure X m'}
    (he : ∀ A, @MeasurableSet X m A → μ A = ν A) : HEq μ ν := by
  subst m'
  exact heq_of_eq (Measure.ext he)

/-- The normalization preserves the completed law at the seed prefix. -/
private theorem completedPrefix_rescaled {Ω : Type v} [MeasurableSpace Ω]
    {P Q : PrefixModel Ω} {t : Cutoff} (h : Rescales P Q t.val t.property) :
    HEq (completedPrefix Q.toPrefixData CodingResidualSpec.unitCutoff)
      (completedPrefix P.toPrefixData t) := by
  have ht : scaledCutoff t.val t.property CodingResidualSpec.unitCutoff = t :=
    Subtype.ext (mul_one t.val)
  have hm : Q.M CodingResidualSpec.unitCutoff = P.M t := (h.prefix_law _).trans (congrArg P.M ht)
  refine measure_heq h.completed fun A hA => ?_
  rw [CodingSeed.completedPrefix_apply _ _ hA,
    CodingSeed.completedPrefix_apply _ _ (h.completed ▸ hA), hm]

private theorem normalized_weightedError {Ω : Type v} [MeasurableSpace Ω]
    {P Q : PrefixModel Ω} {O : Observable P} {O' : Observable Q} {η : ℝ}
    (s : Seed O η) (h : Rescales P Q s.T₀.val s.T₀.property)
    (hl : ∀ i, letter O' i = letter O i) :
    weightedError O' CodingResidualSpec.unitCutoff s.rho s.Y ≤ η := by
  have ht : scaledCutoff s.T₀.val s.T₀.property CodingResidualSpec.unitCutoff = s.T₀ :=
    Subtype.ext (mul_one s.T₀.val)
  simpa only [weightedError, PrefixData.expectation, word, hl, h.residue, h.prefix_law, ht,
    Seed.rho] using s.error_le

/-- The collision premise uses the weight and row length of a seed.
After a change of units those fields can be carried by a seed with a
relaxed accuracy parameter, which the collision premise quantifies over. -/
private def collisionSeedAccuracy {Ω : Type v} [MeasurableSpace Ω] {P Q : PrefixModel Ω}
    {O : Observable P} {η : ℝ} (s : Seed O η) (O' : Observable Q) : ℝ :=
  max 1 (max (1 - ∫ z, s.wIn.toFun z ∂ProfiniteInt.haar)
    (max (weightedError O' s.T₀ s.rho (n := s.n) (fun _ _ => 0))
      (s.M₀ * (messageEntropy Q.toPrefixData s.T₀ s.F₀ (fun _ => (0 : Fin 1)) + 1) / s.n)))

private def collisionSeed {Ω : Type v} [MeasurableSpace Ω] {P Q : PrefixModel Ω}
    {O : Observable P} {η : ℝ} (s : Seed O η) (O' : Observable Q) :
    Seed O' (collisionSeedAccuracy s O') where
  eta_pos := zero_lt_one.trans_le (le_max_left _ _)
  T₀ := s.T₀
  T₀_ge_one := s.T₀_ge_one
  π₀ := s.π₀
  support_range := s.support_range
  primes := s.primes
  divisor_primes := s.divisor_primes
  F₀ := s.F₀
  primes_le := s.primes_le
  wIn := s.wIn
  cutoff_mass := by
    unfold collisionSeedAccuracy
    exact sub_le_comm.mp (le_max_of_le_right (le_max_left _ _))
  M₀ := s.M₀
  M₀_ge_one := s.M₀_ge_one
  weight_bounds := s.weight_bounds
  n := s.n
  n_pos := s.n_pos
  alphabetSize := 1
  message := fun _ => 0
  message_readable := measurable_const.eventuallyMeasurable
  Y := fun _ _ => 0
  decoder_readable := measurable_const.eventuallyMeasurable
  word_bound := by simp
  error_le := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  entropy_le := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

/-- Sum the centered estimates and divide by the fixed positive row length. -/
private theorem finish_bound {n : ℕ} (hn : 0 < n) {a η ε M K : ℝ}
    (T : Fin n → ℝ)
    (hcenter : ∀ i, |T i - a| ≤ ε / 2)
    (hsum : ∑ i, T i ≤ 4 * M * K + 2 * (n : ℝ) * η + (n : ℝ) * (ε / 2))
    (hseed : M * (K + 1) / (n : ℝ) ≤ η) (hM : 0 ≤ M) :
    a ≤ 6 * η + ε := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ (i) : a - ε / 2 ≤ T i := by
    linarith [(abs_le.mp (hcenter i)).1]
  have h₂ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => h₁ i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  have h₃ := (div_le_iff₀ hn').mp hseed
  by_contra! h
  have h₄ := mul_lt_mul_of_pos_left h hn'
  nlinarith

open private measurable_from_finset measurable_from_pieces measurable_window_mem
  measurable_threshold from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private measurable_levelData measurable_sum_levels measurable_selectionWeight
  selectionWeight_nonneg selectionWeight_le retained_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingResidual
open private mem_groupPrimes_iff initial_measurableSet_divides from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSelections

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {Q : PrefixModel Ω}

private theorem measurable_group_mem {X : Type*} [MeasurableSpace X]
    {H : ℕ} {C : ℝ} {y : X → Ω} {w : X → Marks H C} {ξ s : X → ℝ}
    (hy : Measurable[_, CodingVersionsSpec.initial Q H] y) (hw : Measurable w)
    (hξ : Measurable ξ) (hs : Measurable s) (hp : CodingVersionsSpec.PoolReadable H C)
    (p : PoolPrime H C) :
    MeasurableSet {x | p ∈ groupPrimes Q H C (w x) (y x) (ξ x) (s x)} := by
  classical
  have ht : Measurable[_, (CodingVersionsSpec.initial Q H).prod inferInstance]
      (fun x => (y x, w x, ξ x, s x)) := hy.prodMk (hw.prodMk (hξ.prodMk hs))
  have hG j : MeasurableSet {x | j ∈ scoreGroup Q H C (w x) (y x) (ξ x) (s x)} := by
    simp only [scoreGroup, Finset.mem_filter, Set.ofPred_and]
    let Y := Ω × Marks H C × ℝ × ℝ
    let mY := (CodingVersionsSpec.initial Q H).prod
      (inferInstance : MeasurableSpace (Marks H C × ℝ × ℝ))
    let f : X → Y := fun x => (y x, w x, ξ x, s x)
    have hws : Measurable (fun x => j ∈ window Q H (y x) (ξ x)) :=
      @Measurable.comp X Y Prop _ mY _ (fun z => j ∈ window Q H z.1 z.2.2.1) f
        (measurable_window_mem Q H C j) ht
    have hsc : Measurable (fun x => positionScore Q H C (w x) (y x) j) :=
      @Measurable.comp X Y ℝ _ mY _ (fun z => positionScore Q H C z.2.1 z.1 j) f
        (measurable_threshold Q H C hp j) ht
    exact hws.setOf.inter (measurableSet_eq_fun hsc hs)
  have hdiv (p : PoolPrime H C) (j : ℤ) :
      MeasurableSet {x | ProfiniteInt.Divides p.val.val (Q.z (y x) + (j : ProfiniteInt))} :=
    hy (initial_measurableSet_divides Q H p.val (by exact_mod_cast hp p.val p.property) j)
  simp only [mem_groupPrimes_iff, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  exact MeasurableSet.iUnion fun j => (hG j).inter
    ((MeasurableSet.iInter fun k => by
      by_cases hk : k < j
      · simpa [hk, Set.compl_ofPred] using (hG k).compl
      · simp [hk]).inter
        ((measurableSet_lt measurable_const ((measurable_pi_apply p).comp hw)).inter
          (hdiv p j)))

private theorem measurable_hit {X : Type*} [MeasurableSpace X]
    {H : ℕ} {C : ℝ} {b d : ℕ+} {n : ℕ} (i : Fin n)
    {y : X → Ω} {w : X → Marks H C} {ξ s : X → ℝ}
    (hy : Measurable[_, CodingVersionsSpec.initial Q H] y) (hw : Measurable w)
    (hξ : Measurable ξ) (hs : Measurable s) (hp : CodingVersionsSpec.PoolReadable H C) :
    Measurable (fun x => hitIndicator Q H C (w x) b d i (y x) (ξ x) (s x)) := by
  classical
  have hdiv (p : PoolPrime H C) (j : ℤ) :
      MeasurableSet {x | ProfiniteInt.Divides p.val.val (Q.z (y x) + (j : ProfiniteInt))} :=
    hy (initial_measurableSet_divides Q H p.val (by exact_mod_cast hp p.val p.property) j)
  unfold hitIndicator
  apply Measurable.ite _ measurable_const measurable_const
  simp only [HitsGroup, Finset.Nonempty, Finset.mem_inter, CodingHitsSpec.hitPrimes,
    Finset.mem_filter, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun p => (measurable_group_mem hy hw hξ hs hp p).inter
    ((MeasurableSet.const _).inter (hdiv p _))

private theorem measurable_dropSum {X : Type*} [MeasurableSpace X]
    (O : Observable Q) {H : ℕ} {C : ℝ} (hp : CodingVersionsSpec.PoolReadable H C)
    (b d : ℕ+) (j : ℤ) {y : X → Ω} {w : X → Marks H C} {ξ : X → ℝ}
    (hy : Measurable[_, CodingVersionsSpec.initial Q H] y)
    (hw : Measurable w) (hξ : Measurable ξ) (f : X → ℝ → ℝ)
    (hf : ∀ s : X → ℝ, Measurable s → Measurable (fun x => f x (s x))) :
    Measurable (fun x => ∑ s ∈ scoreLevels Q H C (w x) (y x) (ξ x),
      riskDrop O H C (w x) j (y x) (ξ x) s * f x s) := by
  classical
  have ht : Measurable[_, (CodingVersionsSpec.initial Q H).prod inferInstance]
      (fun x => (y x, w x, ξ x, (0 : ℝ))) :=
    hy.prodMk (hw.prodMk (hξ.prodMk measurable_const))
  let Y := Ω × Marks H C × ℝ × ℝ
  let mY := (CodingVersionsSpec.initial Q H).prod
    (inferInstance : MeasurableSpace (Marks H C × ℝ × ℝ))
  let jtuple : X → Y := fun x => (y x, w x, ξ x, 0)
  have hI : Measurable (fun x => window Q H (y x) (ξ x)) :=
    measurable_finset_iff.mpr fun k =>
      @Measurable.comp X Y Prop _ mY _ (fun z => k ∈ window Q H z.1 z.2.2.1) jtuple
        (measurable_window_mem Q H C k) ht
  have hscore (k : ℤ) : Measurable (fun x => positionScore Q H C (w x) (y x) k) :=
    @Measurable.comp X Y ℝ _ mY _ (fun z => positionScore Q H C z.2.1 z.1 k) jtuple
      (measurable_threshold Q H C hp k) ht
  have hRisk (A : Finset ℤ) : Measurable (fun x => finiteRisk O H j A (y x)) := by
    have hr : Measurable[CodingVersionsSpec.initial Q H] (finiteRisk O H j A) := by
      unfold finiteRisk
      exact stronglyMeasurable_condExp.measurable
    exact hr.comp hy
  refine measurable_sum_levels _ hI _ hscore _ fun k => ?_
  have hdata := measurable_levelData Q H C b d (n := 0) hy hw hξ (hscore k) hp
  exact ((measurable_from_finset _ hdata.1 _ hRisk).sub
    (measurable_from_finset _ hdata.2.1 _ hRisk)).mul (hf _ (hscore k))

private theorem sample_completed_measurable {A : Type*} [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure A} [SFinite ν]
    (hμ : μ ≪ Q.toPrefixData.reference) {f : Ω × A → ℝ}
    (hf : Measurable[Q.toPrefixData.completedSpace.prod inferInstance] f) :
    AEStronglyMeasurable f (μ.prod ν) := by
  have h : Measurable[inferInstanceAs (MeasurableSpace (NullMeasurableSpace (Ω × A) (μ.prod ν))),
      Q.toPrefixData.completedSpace.prod inferInstance] (id : Ω × A → Ω × A) := by
    have hx : @NullMeasurable Ω Ω mΩ Q.toPrefixData.completedSpace id μ := by
      intro S hS
      obtain ⟨T, hT, hST⟩ := hS
      exact ⟨T, hT, hμ.ae_le hST⟩
    have hfst : Measurable[inferInstanceAs (MeasurableSpace (NullMeasurableSpace (Ω × A) (μ.prod ν))),
        Q.toPrefixData.completedSpace] (Prod.fst : Ω × A → Ω) :=
      @NullMeasurable.comp_fst Ω A Ω mΩ _ Q.toPrefixData.completedSpace μ ν _ hx
    have hsnd : Measurable[inferInstanceAs (MeasurableSpace (NullMeasurableSpace (Ω × A) (μ.prod ν)))]
        (Prod.snd : Ω × A → A) := fun _ hs => (measurable_snd hs).nullMeasurableSet
    exact hfst.prodMk hsnd
  exact (show NullMeasurable f (μ.prod ν) from hf.comp h).aemeasurable.aestronglyMeasurable

open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws

private theorem auxiliaryLaw_support (H : ℕ) :
    ∀ᵐ d ∂auxiliaryLaw H, d ∈ auxiliaryFactors H := by
  refine ae_iff_of_countable.mpr fun d hd => ?_
  by_contra h
  exact hd ((CodingDraws.auxiliaryLawSingleton H d).trans (ite_eq_right h))

private theorem positiveScale_val {d : ℕ} (hd : 0 < d) :
    (positiveScale d).val = d := max_eq_right hd

private theorem upper_ae {H : ℕ} {C D : ℝ} (b : ℕ+)
    [SFinite (auxiliaryLaw H)] [SFinite (marksLaw H C D)] [SFinite offsetLaw]
    {p : Ω → Prop} (hp : ∀ᵐ y ∂Q.toPrefixData.reference, p y) :
    ∀ᵐ x ∂sampleLaw Q H C D, p (upperSample Q b (positiveScale x.2.1) x.1) := by
  have h (d : ℕ) : ∀ᵐ x ∂Q.M CodingResidualSpec.unitCutoff,
      p (upperSample Q b (positiveScale d) x) :=
    (CodingModel.prefix_absolutelyContinuous Q.toPrefixData _).ae_le
      ((CodingObservable.dilation_nonsingular Q (b * positiveScale d)).ae hp)
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr h)).mono fun x hx => hx x.2.1


private abbrev Draw (Ω : Type v) (H : ℕ) (C : ℝ) := Ω × ℕ × Marks H C × ℝ

private def rowIntegrand (O : Observable Q) (s : SeedEnergyData)
    (H : ℕ) (C D : ℝ) (b : ℕ+) (i : Fin s.n) (X : Draw Ω H C) : ℝ :=
  let d := positiveScale X.2.1
  let y := upperSample Q b d X.1
  selectionWeight Q H C D X.2.2.1 b d s.n y *
    s.rho (Q.z X.1 + (i.val : ProfiniteInt)) *
      targetEnergy O H C X.2.2.1 b d i y X.2.2.2

private def collisionTerm (O : Observable Q) (s : SeedEnergyData)
    (H : ℕ) (C D : ℝ) (b : ℕ+) (i k : Fin s.n) (X : Draw Ω H C) : ℝ :=
  let d := positiveScale X.2.1
  let y := upperSample Q b d X.1
  let w := X.2.2.1
  let ξ := X.2.2.2
  selectionWeight Q H C D w b d s.n y * s.rho (Q.z X.1 + (i.val : ProfiniteInt)) *
    ∑ r ∈ scoreLevels Q H C w y ξ,
      targetDrop O H C w b d i y ξ r *
        hitIndicator Q H C w b d i y ξ r * hitIndicator Q H C w b d k y ξ r

private def retainedTerm (O : Observable Q) (s : SeedEnergyData)
    (H : ℕ) (C D : ℝ) (b : ℕ+) (X : Draw Ω H C) : ℝ :=
  let d := positiveScale X.2.1
  let y := upperSample Q b d X.1
  let w := X.2.2.1
  let ξ := X.2.2.2
  selectionWeight Q H C D w b d s.n y *
    ∑ i : Fin s.n, ∑ r ∈ scoreLevels Q H C w y ξ,
      s.rho (Q.z X.1 + (i.val : ProfiniteInt)) *
        retainedIndicator Q H C w b d i y ξ r * targetDrop O H C w b d i y ξ r

private theorem row_le_retained_add_collisions (O : Observable Q) (s : SeedEnergyData)
    {H : ℕ} {C D : ℝ} (hθ : 0 ≤ markProbability H D) (b : ℕ+) (X : Draw Ω H C)
    (hdrop : let d := positiveScale X.2.1
      ∀ j r, 0 ≤ riskDrop O H C X.2.2.1 j (upperSample Q b d X.1) X.2.2.2 r) :
    ∑ i, rowIntegrand O s H C D b i X ≤ retainedTerm O s H C D b X +
      ∑ i : Fin s.n, ∑ k ∈ Finset.univ.erase i, collisionTerm O s H C D b i k X := by
  classical
  let d := positiveScale X.2.1
  let y := upperSample Q b d X.1
  let w := X.2.2.1
  let ξ := X.2.2.2
  let W := selectionWeight Q H C D w b d s.n y
  let R := scoreLevels Q H C w y ξ
  let ρ := fun i : Fin s.n => s.rho (Q.z X.1 + (i.val : ProfiniteInt))
  let a := fun (i : Fin s.n) r => targetDrop O H C w b d i y ξ r
  let I := fun (i : Fin s.n) r => hitIndicator Q H C w b d i y ξ r
  let J := fun (i : Fin s.n) r => retainedIndicator Q H C w b d i y ξ r
  have hW : 0 ≤ W := selectionWeight_nonneg Q hθ w b d s.n y
  have ha (i : Fin s.n) r : 0 ≤ a i r := hdrop _ _
  have hρ i : 0 ≤ ρ i := (s.weight_bounds _).1
  change (∑ i, W * ρ i * ∑ r ∈ R, a i r * I i r) ≤
    W * (∑ i, ∑ r ∈ R, ρ i * J i r * a i r) +
      ∑ i : Fin s.n, ∑ k ∈ Finset.univ.erase i,
        W * ρ i * ∑ r ∈ R, a i r * I i r * I k r
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ.erase i), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have h := mul_le_mul_of_nonneg_left (hitIndicator_le_retained_add_collisions Q H C w b d i y ξ r)
    (mul_nonneg (mul_nonneg hW (hρ i)) (ha i r))
  change W * ρ i * a i r * I i r ≤ W * ρ i * a i r *
    (J i r + ∑ k ∈ Finset.univ.erase i, I i r * I k r) at h
  rw [mul_add, Finset.mul_sum] at h
  convert h using 1
  · ring
  · congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      ring

private theorem log_large {H : ℕ} {D : ℝ} (hL : 1 < logHeight H) :
    0 < markProbability H D := Real.rpow_pos_of_pos (zero_lt_one.trans hL) _

private theorem sample_ae_auxiliary {H : ℕ} {C D : ℝ}
    [SFinite (auxiliaryLaw H)] [SFinite (marksLaw H C D)] [SFinite offsetLaw] :
    ∀ᵐ X ∂sampleLaw Q H C D, X.2.1 ∈ auxiliaryFactors H :=
  Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (auxiliaryLaw_support H))

open private ae_completedPrefix from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingResidual

private theorem completedPrefix_preserving {P : PrefixModel Ω} (t : Cutoff) :
    @MeasurePreserving Ω Ω P.toPrefixData.completedSpace mΩ id (completedPrefix P.toPrefixData t)
      (P.M t) := by
  have hm : Measurable[P.toPrefixData.completedSpace, mΩ] (id : Ω → Ω) :=
    fun _ h => h.nullMeasurableSet
  have he : @Measure.map Ω Ω P.toPrefixData.completedSpace mΩ id
      (completedPrefix P.toPrefixData t) = P.M t := by
    ext A hA
    rw [@Measure.map_apply Ω Ω P.toPrefixData.completedSpace mΩ _ _ hm _ hA, Set.preimage_id]
    exact CodingSeed.completedPrefix_apply _ _ hA.nullMeasurableSet
  exact @MeasurePreserving.mk Ω Ω P.toPrefixData.completedSpace mΩ id _ _ hm he

private theorem ae_seedLaw_iff {p : Ω → Prop} :
    (∀ᵐ x ∂CodingResidualSpec.seedLaw Q, p x) ↔
      ∀ᵐ x ∂Q.M CodingResidualSpec.unitCutoff, p x := by
  refine ⟨?_, ae_completedPrefix Q CodingResidualSpec.unitCutoff⟩
  intro hp
  let μ := CodingResidualSpec.seedLaw Q
  let A := {x | ¬ p x}
  have hn : μ A = 0 := ae_iff.mp hp
  let B := @toMeasurable Ω Q.toPrefixData.completedSpace μ A
  have hB : MeasurableSet[Q.toPrefixData.completedSpace] B := @measurableSet_toMeasurable Ω Q.toPrefixData.completedSpace μ A
  have hAB : A ⊆ B := @subset_toMeasurable Ω Q.toPrefixData.completedSpace μ A
  have hμB : μ B = 0 := (@measure_toMeasurable Ω Q.toPrefixData.completedSpace μ A).trans hn
  exact ae_iff.mpr (measure_mono_null hAB
    ((CodingSeed.completedPrefix_apply Q.toPrefixData _ hB).symm.trans hμB))

private theorem measurable_sample_fixed {H : ℕ} {C : ℝ} {f : Draw Ω H C → ℝ}
    (g : ℕ → Ω × Marks H C × ℝ → ℝ)
    (hg : ∀ d, Measurable[Q.toPrefixData.completedSpace.prod inferInstance] (g d))
    (he : ∀ X : Draw Ω H C, f X = g X.2.1 (X.1, X.2.2)) :
    Measurable[Q.toPrefixData.completedSpace.prod inferInstance] f := by
  letI : MeasurableSpace Ω := Q.toPrefixData.completedSpace
  have hd : Measurable (fun X : Draw Ω H C => X.2.1) :=
    measurable_fst.comp measurable_snd
  have hx : Measurable (fun X : Draw Ω H C => (X.1, X.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine measurable_from_pieces _ (fun d X => g d (X.1, X.2.2))
    (fun d => {X | X.2.1 = d}) (fun d => (hg d).comp hx)
    (fun d => hd (measurableSet_singleton d)) (fun X => ⟨X.2.1, rfl⟩) ?_
  intro d X hX
  change X.2.1 = d at hX
  rw [he, hX]

private theorem measurable_fixed_upper {H : ℕ} {C : ℝ} (b d : ℕ+) :
    Measurable[Q.toPrefixData.completedSpace.prod
      (inferInstance : MeasurableSpace (Marks H C × ℝ)), CodingVersionsSpec.initial Q H]
      (fun X : Ω × Marks H C × ℝ => upperSample Q b d X.1) := by
  have hd : Measurable[Q.toPrefixData.completedSpace, Q.toPrefixData.completedSpace]
      (Q.D (b * d)) := by
    intro A hA
    obtain ⟨B, hB, hAB⟩ := hA
    exact ⟨_, Q.measurable_D _ hB, (CodingObservable.dilation_nonsingular Q (b * d)).ae hAB⟩
  exact (hd.mono le_rfl (CodingModel.information_le_completed Q.toPrefixData H)).comp measurable_fst

private theorem selection_integrable {H : ℕ} {C D : ℝ}
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw] (hθ : 0 < markProbability H D)
    (O : Observable Q) (s : SeedEnergyData) (b : ℕ+) (i : Fin s.n)
    (factor : ℕ+ → Marks H C → Ω → ℝ → ℝ → ℝ)
    (hp : CodingVersionsSpec.PoolReadable H C)
    (hfactor : ∀ d (g : Ω × Marks H C × ℝ → ℝ),
      Measurable[Q.toPrefixData.completedSpace.prod inferInstance] g →
      Measurable[Q.toPrefixData.completedSpace.prod inferInstance]
        (fun X : Ω × Marks H C × ℝ =>
          factor d X.2.1 (upperSample Q b d X.1) X.2.2 (g X)))
    (hbound : ∀ d w y ξ r, factor d w y ξ r ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun X : Draw Ω H C =>
      let d := positiveScale X.2.1
      let y := upperSample Q b d X.1
      let w := X.2.2.1
      let ξ := X.2.2.2
      selectionWeight Q H C D w b d s.n y * s.rho (Q.z X.1 + (i.val : ProfiniteInt)) *
        ∑ r ∈ scoreLevels Q H C w y ξ, targetDrop O H C w b d i y ξ r * factor d w y ξ r)
      (sampleLaw Q H C D) := by
  letI : IsProbabilityMeasure (Q.M CodingResidualSpec.unitCutoff) := Q.probability _
  letI : IsProbabilityMeasure (sampleLaw Q H C D) := inferInstanceAs
    (IsProbabilityMeasure ((Q.M CodingResidualSpec.unitCutoff).prod
      ((auxiliaryLaw H).prod ((marksLaw H C D).prod offsetLaw))))
  let g (d : ℕ+) (X : Ω × Marks H C × ℝ) :=
    let y := upperSample Q b d X.1
    let w := X.2.1
    let ξ := X.2.2
    selectionWeight Q H C D w b d s.n y * s.rho (Q.z X.1 + (i.val : ProfiniteInt)) *
      ∑ r ∈ scoreLevels Q H C w y ξ, targetDrop O H C w b d i y ξ r * factor d w y ξ r
  have hg (d : ℕ+) : Measurable[Q.toPrefixData.completedSpace.prod inferInstance] (g d) := by
    let X := Ω × Marks H C × ℝ
    let K := Q.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace (Marks H C × ℝ))
    let y := fun X : X => upperSample Q b d X.1
    letI : MeasurableSpace X := K
    have hy' : Measurable[K, CodingVersionsSpec.initial Q H] y :=
      measurable_fixed_upper b d
    have hw : Measurable[K] (fun X : X => X.2.1) := measurable_fst.comp measurable_snd
    have hξ : Measurable[K] (fun X : X => X.2.2) := measurable_snd.comp measurable_snd
    have hz₀ : Measurable[Q.toPrefixData.completedSpace] Q.z :=
      fun _ A => (Q.measurable_z A).nullMeasurableSet
    have hW : Measurable[K] (fun X : X => selectionWeight Q H C D X.2.1 b d s.n (y X)) :=
      measurable_selectionWeight b d s.n
        (((Q.measurable_z.comp (Q.measurable_D (b * d))).mono
          (fun _ A => A.nullMeasurableSet) le_rfl).comp measurable_fst) hw
    have hρ : Measurable[K] (fun X : X => s.rho (Q.z X.1 + (i.val : ProfiniteInt))) :=
      (CodingWeight.measurable_weight s.π₀ s.wIn).comp
        ((continuous_id.add continuous_const).measurable.comp (hz₀.comp measurable_fst))
    exact (hW.mul hρ).mul (measurable_dropSum O hp b d _ hy' hw hξ _ (hfactor d))
  have hm := measurable_sample_fixed (Q := Q) (fun d => g (positiveScale d))
    (fun d => hg (positiveScale d)) (fun _ => rfl)
  refine Integrable.of_bound
    (sample_completed_measurable (Q := Q) (CodingModel.prefix_absolutelyContinuous _ _) hm)
    (((max 1 (markProbability H D)⁻¹) ^ (offsets s.n).card) * s.M₀) ?_
  filter_upwards [upper_ae (Q := Q) (H := H) (C := C) (D := D) b
    (CodingVersions.groupDrops O H)] with X hX
  let d := positiveScale X.2.1
  let y := upperSample Q b d X.1
  let w := X.2.2.1
  let ξ := X.2.2.2
  let W := selectionWeight Q H C D w b d s.n y
  let ρ := s.rho (Q.z X.1 + (i.val : ProfiniteInt))
  let a := fun r => targetDrop O H C w b d i y ξ r
  let S := scoreLevels Q H C w y ξ
  have hWn : 0 ≤ W := selectionWeight_nonneg Q hθ.le w b d s.n y
  have hW := selectionWeight_le Q hθ w b d s.n y
  have hρ : ρ ∈ Set.Icc 0 s.M₀ := s.weight_bounds _
  have ha (r) : 0 ≤ a r := (hX C w ξ).1 _ _
  have ha' : ∑ r ∈ S, a r ≤ 1 := (hX C w ξ).2.1 _
  have hS₀ : 0 ≤ ∑ r ∈ S, a r * factor d w y ξ r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (ha r) (hbound d w y ξ r).1
  have hS₁ : ∑ r ∈ S, a r * factor d w y ξ r ≤ 1 := by
    refine (Finset.sum_le_sum (fun r _ => ?_)).trans ha'
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound d w y ξ r).2 (ha r)
  change ‖W * ρ * (∑ r ∈ S, a r * factor d w y ξ r)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hWn hρ.1) hS₀)]
  exact (mul_le_of_le_one_right (mul_nonneg hWn hρ.1) hS₁).trans
    (mul_le_mul hW hρ.2 hρ.1 (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))

omit mΩ in
private theorem lowerIncrement_congr {m m' K K' A A' B B' : MeasurableSpace Ω}
    {μ : @Measure Ω m} {ν : @Measure Ω m'} (hm : m = m') (hμ : HEq μ ν)
    (hK : K = K') (hA : A = A') (hB : B = B') (f : Ω → ℝ) :
    @condExp Ω ℝ K m _ _ μ
      (fun x => (@condExp Ω ℝ B m _ _ μ f x - @condExp Ω ℝ A m _ _ μ f x) ^ 2) =
    @condExp Ω ℝ K' m' _ _ ν
      (fun x => (@condExp Ω ℝ B' m' _ _ ν f x - @condExp Ω ℝ A' m' _ _ ν f x) ^ 2) := by
  subst m' K' A' B'
  cases eq_of_heq hμ
  rfl

private theorem normalized_increment {P : PrefixModel Ω} {O : Observable P} {O' : Observable Q}
    {η : ℝ} (s : Seed O η) (h : Rescales P Q s.T₀.val s.T₀.property)
    (hl : ∀ i, letter O' i = letter O i) (H : ℕ) (b d : ℕ+) (i : Fin s.n)
    (A B : Finset ℤ) :
    CodingResidualSpec.lowerIncrement O' H b d (fun x => s.Y x i) A B =
      CodingChainChargeSpec.increment O s H (b * d) i A B := by
  have hL (L : Finset ℤ) : CodingResidualSpec.lowerInformation O' H b d L =
      CodingChainChargeSpec.lowerInformation O H (b * d) L := by
    have hd : upperSample Q b d = P.D (b * d) := congrFun h.dilation (b * d)
    simp only [CodingResidualSpec.lowerInformation, CodingChainChargeSpec.lowerInformation,
      CodingResidualSpec.initial, CodingVersionsSpec.initial, h.low_prime, hl, hd]
  unfold CodingResidualSpec.lowerIncrement CodingChainChargeSpec.increment
  exact lowerIncrement_congr h.completed (completedPrefix_rescaled h) (h.low_prime _) (hL A) (hL B) _

private theorem normalized_window {P : PrefixModel Ω} {t : Cutoff}
    (h : Rescales P Q t.val t.property) (H : ℕ) (y : Ω) (ξ : ℝ) :
    window Q H y ξ = CodingChainChargeSpec.seedWindow P t H y ξ := by
  simp only [window, CodingChainChargeSpec.seedWindow, h.coordinate]

private theorem normalized_retained {P : PrefixModel Ω} {t : Cutoff}
    (h : Rescales P Q t.val t.property) (H : ℕ) (C : ℝ) (w : Marks H C)
    (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ r : ℝ) :
    Retained Q H C w b d i y ξ r ↔
      CodingChainChargeSpec.retained P H C w b d y
        (CodingChainChargeSpec.seedWindow P t H y ξ) r i := by
  classical
  have hscore : positionScore Q H C w y = positionScore P H C w y := by
    funext j
    simp only [positionScore, h.residue]
  have hprime : groupPrimes Q H C w y ξ r = CodingChainChargeSpec.primesAtLevel P H C w y
      (CodingChainChargeSpec.seedWindow P t H y ξ) r := by
    let G (T : Finset ℤ) (z : ProfiniteInt) : Finset (pool H C) :=
      if hT : T.Nonempty then Finset.univ.filter (fun p =>
        0 < w p ∧ ProfiniteInt.Divides p.val.val (z + (T.min' hT : ProfiniteInt))) else ∅
    change G (scoreGroup Q H C w y ξ r) (Q.z y) =
      G ((CodingChainChargeSpec.seedWindow P t H y ξ).filter
        (fun j => positionScore P H C w y j = r)) (P.z y)
    simp only [scoreGroup, normalized_window h, hscore, h.residue]
  simp only [Retained, HitsGroup, CodingChainChargeSpec.retained, hprime, h.residue]

private def messageTerm {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (s : Seed O η) (H : ℕ) (C D : ℝ) (b : ℕ+) (X : Draw Ω H C) : ℝ :=
  let d := positiveScale X.2.1
  let y := upperSample P b d X.1
  selectionWeight P H C D X.2.2.1 b d s.n y *
    CodingChainChargeSpec.charge O s H C b d X.1 X.2.2.1 X.2.2.2

private def residualTerm {P : PrefixModel Ω} {O : Observable P} {O' : Observable Q}
    {η : ℝ} (s : Seed O η) (H : ℕ) (C D : ℝ) (b : ℕ+) (X : Draw Ω H C) : ℝ :=
  let d := positiveScale X.2.1
  let y := upperSample Q b d X.1
  selectionWeight Q H C D X.2.2.1 b d s.n y *
    CodingResidualSpec.retainedResidual O' H C X.2.2.1 b d X.2.2.2 s.rho s.Y X.1

private theorem messageTerm_eq {P : PrefixModel Ω} {O : Observable P} {O' : Observable Q}
    {η : ℝ} (s : Seed O η) (h : Rescales P Q s.T₀.val s.T₀.property)
    (hl : ∀ i, letter O' i = letter O i) (H : ℕ) (C D : ℝ) (b : ℕ+) (X : Draw Ω H C) :
    messageTerm s H C D b X =
      let d := positiveScale X.2.1
      let y := upperSample Q b d X.1
      let w := X.2.2.1
      let ξ := X.2.2.2
      selectionWeight Q H C D w b d s.n y *
        ∑ i : Fin s.n, ∑ r ∈ scoreLevels Q H C w y ξ,
          s.rho (Q.z X.1 + (i.val : ProfiniteInt)) * retainedIndicator Q H C w b d i y ξ r *
          CodingResidualSpec.groupIncrement O' H C w b d ξ (fun x => s.Y x i) X.1 r := by
  classical
  let d := positiveScale X.2.1
  let y := upperSample Q b d X.1
  let w := X.2.2.1
  let ξ := X.2.2.2
  have hy : upperSample P b d X.1 = y := by simp only [y, upperSample, h.dilation]
  have hW : selectionWeight P H C D w b d s.n y =
      selectionWeight Q H C D w b d s.n y := by simp only [selectionWeight, h.residue]
  have hscore : positionScore Q H C w y = positionScore P H C w y := by
    funext j
    simp only [positionScore, h.residue]
  have hy' : upperSample P b (positiveScale X.2.1) X.1 =
      upperSample Q b (positiveScale X.2.1) X.1 := hy
  unfold messageTerm CodingChainChargeSpec.charge
  dsimp only
  simp only [hy']
  rw [hW]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_congr (by
    change (CodingChainChargeSpec.seedWindow P s.T₀ H y ξ).image (positionScore P H C w y) =
      scoreLevels Q H C w y ξ
    simp only [scoreLevels, normalized_window h, hscore]) ?_
  intro r _
  have hI := normalized_increment s h hl H b d i
    (CodingResidualSpec.beforeGroup Q H C w y ξ r) (revealedIndices Q H C w y ξ r)
  simp only [CodingResidualSpec.beforeGroup, revealedIndices, hscore, normalized_window h] at hI
  rw [← hI]
  rw [← (normalized_retained h H C w b d i y ξ r).eq]
  unfold retainedIndicator CodingResidualSpec.groupIncrement lowerWeight Seed.rho
  change _ = _ * _ * CodingResidualSpec.lowerIncrement O' H b d _ _ _ X.1
  simp only [h.residue, CodingResidualSpec.beforeGroup, revealedIndices, normalized_window h]
  split
  · rw [mul_one]
    congr 1
    have he : positionScore Q H C X.2.2.1 (upperSample Q b (positiveScale X.2.1) X.1) =
        positionScore P H C w y := hscore
    rw [he]
  · rw [mul_zero, zero_mul]

private theorem retained_le_split {P : PrefixModel Ω} {O : Observable P} {O' : Observable Q}
    {η : ℝ} (s : Seed O η) (h : Rescales P Q s.T₀.val s.T₀.property)
    (hl : ∀ i, letter O' i = letter O i) {H : ℕ} {C D : ℝ}
    (hθ : 0 ≤ markProbability H D) (b : ℕ+) (X : Draw Ω H C)
    (hpoint :
      let d := positiveScale X.2.1
      let y := upperSample Q b d X.1
      let w := X.2.2.1
      let ξ := X.2.2.2
      ∀ (i : Fin s.n) r,
        targetDrop O' H C w b d i y ξ r ≤
          2 * CodingResidualSpec.groupIncrement O' H C w b d ξ (fun x => s.Y x i) X.1 r +
          2 * CodingResidualSpec.groupIncrement O' H C w b d ξ
            (fun x => word O' s.n x i - s.Y x i) X.1 r) :
    retainedTerm O' (.ofSeed s) H C D b X ≤
      2 * messageTerm s H C D b X + 2 * residualTerm (O' := O') s H C D b X := by
  let d := positiveScale X.2.1
  let y := upperSample Q b d X.1
  let w := X.2.2.1
  let ξ := X.2.2.2
  let W := selectionWeight Q H C D w b d s.n y
  let A := fun (i : Fin s.n) r => s.rho (Q.z X.1 + (i.val : ProfiniteInt)) *
    retainedIndicator Q H C w b d i y ξ r
  let R := scoreLevels Q H C w y ξ
  let G := fun (i : Fin s.n) r =>
    CodingResidualSpec.groupIncrement O' H C w b d ξ (fun x => s.Y x i) X.1 r
  let E := fun (i : Fin s.n) r =>
    CodingResidualSpec.groupIncrement O' H C w b d ξ
      (fun x => word O' s.n x i - s.Y x i) X.1 r
  have hW : 0 ≤ W := selectionWeight_nonneg Q hθ w b d s.n y
  have hA (i) r : 0 ≤ A i r := mul_nonneg (s.weight_bounds _).1 (retained_bounds Q H C w b d i y ξ r).1
  rw [messageTerm_eq s h hl]
  change W * (∑ i, ∑ r ∈ R, A i r * targetDrop O' H C w b d i y ξ r) ≤
    2 * (W * ∑ i, ∑ r ∈ R, A i r * G i r) + 2 * (W * ∑ i, ∑ r ∈ R, A i r * E i r)
  calc
    _ ≤ W * (∑ i, ∑ r ∈ R, A i r * (2 * G i r + 2 * E i r)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpoint i r) (hA i r)) hW
    _ = _ := by
      simp_rw [mul_add, show ∀ a b : ℝ, a * (2 * b) = 2 * (a * b) by intros; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring


private theorem integral_draws {H : ℕ} {C D : ℝ}
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw] {f : Draw Ω H C → ℝ}
    (hf : Integrable f (sampleLaw Q H C D)) :
    (∫ X, f X ∂sampleLaw Q H C D) = ∫ x, ∫ d, ∫ w, ∫ ξ,
      f (x, d, w, ξ) ∂offsetLaw ∂marksLaw H C D ∂auxiliaryLaw H
        ∂Q.M CodingResidualSpec.unitCutoff := by
  letI : IsProbabilityMeasure (Q.M ⟨1, zero_lt_one⟩) := Q.probability _
  unfold sampleLaw at hf ⊢
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with d hd
  exact integral_prod _ hd

private theorem lintegral_draws_swap {H : ℕ} {C D : ℝ}
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw] {f : Draw Ω H C → ℝ≥0∞}
    (hf : AEMeasurable f (sampleLaw Q H C D)) :
    (∫⁻ X, f X ∂sampleLaw Q H C D) = ∫⁻ d, ∫⁻ x, ∫⁻ ξ, ∫⁻ w,
      f (x, d, w, ξ) ∂marksLaw H C D ∂offsetLaw
        ∂Q.M CodingResidualSpec.unitCutoff ∂auxiliaryLaw H := by
  let μ := Q.M CodingResidualSpec.unitCutoff
  let ν := (marksLaw H C D).prod offsetLaw
  let τ := auxiliaryLaw H
  letI : IsProbabilityMeasure μ := Q.probability _
  let g : (Ω × ℕ) × Marks H C × ℝ → ℝ≥0∞ := f ∘ MeasurableEquiv.prodAssoc
  have hm := measurePreserving_prodAssoc μ τ ν
  have hg : AEMeasurable g ((μ.prod τ).prod ν) := hf.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
  change (∫⁻ X, f X ∂μ.prod (τ.prod ν)) = _
  calc
    _ = ∫⁻ X, g X ∂(μ.prod τ).prod ν := by
      have ht := hf
      change AEMeasurable f (μ.prod (τ.prod ν)) at ht
      rw [← hm.map_eq] at ht
      simpa only [hm.map_eq, g, Function.comp_apply] using
        (lintegral_map' ht hm.measurable.aemeasurable)
    _ = ∫⁻ k, ∫⁻ z, g (k, z) ∂ν ∂μ.prod τ := lintegral_prod _ hg
    _ = ∫⁻ d, ∫⁻ x, ∫⁻ z, g ((x, d), z) ∂ν ∂μ ∂τ :=
      lintegral_prod_symm _ hg.lintegral_prod_right'
    _ = _ := by
      have hk : ∀ᵐ k ∂μ.prod τ, AEMeasurable (fun z => g (k, z)) ν := by
        have ha : ∀ᵐ k ∂μ.prod τ, (fun z => g (k, z)) =ᵐ[ν] fun z => hg.mk g (k, z) :=
          Measure.ae_ae_of_ae_prod hg.ae_eq_mk
        filter_upwards [ha] with k hk
        exact (hg.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr hk.symm
      apply lintegral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hk)] with d hd
      exact lintegral_congr_ae (hd.mono fun x hx => lintegral_prod_symm _ hx)

private theorem message_bound {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (s : Seed O η) (h : Rescales P Q s.T₀.val s.T₀.property)
    {H : ℕ} {C D : ℝ} (b : ℕ+) (hθ : 0 ≤ markProbability H D)
    (hH : s.F₀ ≤ (H : ℝ))
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw]
    (hc : CodingChainChargeSpec.meanCharge O s H C D b ≤ ENNReal.ofReal (2 * s.M₀ * s.K₀)) :
    Integrable (messageTerm s H C D b) (sampleLaw Q H C D) ∧
      (∫ X, messageTerm s H C D b X ∂sampleLaw Q H C D) ≤ 2 * s.M₀ * s.K₀ := by
  let t := CodingResidualSpec.unitCutoff
  have hm : Q.M t = P.M s.T₀ := by
    rw [h.prefix_law]
    exact congrArg P.M (Subtype.ext (mul_one s.T₀.val))
  let f := messageTerm s H C D b
  have hs : Measurable[Q.toPrefixData.completedSpace.prod inferInstance] f := by
    refine measurable_sample_fixed (Q := Q) (fun d X => f (X.1, d, X.2)) (fun d => ?_) (fun _ => rfl)
    rw [h.completed]
    exact CodingChainCharge.measurable_weightedCharge O s H C D b (positiveScale d)
  have hf : AEStronglyMeasurable f (sampleLaw Q H C D) :=
    sample_completed_measurable (Q := Q) (CodingModel.prefix_absolutelyContinuous _ _) hs
  have hfixed (d : ℕ) : ∀ᵐ x ∂Q.M t, ∀ w ξ,
      0 ≤ CodingChainChargeSpec.charge O s H C b (positiveScale d) x w ξ := by
    rw [hm]
    exact (CodingChainCharge.pointwiseCharge O s H C b (positiveScale d) hH).mono
      fun _ hx w ξ => (hx w ξ).1
  have hnn : 0 ≤ᵐ[sampleLaw Q H C D] f :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr hfixed)).mono fun X hx =>
      mul_nonneg (selectionWeight_nonneg P hθ _ _ _ _ _) (hx X.2.1 X.2.2.1 X.2.2.2)
  have hle : (∫⁻ X, ENNReal.ofReal (f X) ∂sampleLaw Q H C D) ≤
      ENNReal.ofReal (2 * s.M₀ * s.K₀) := by
    have hfm : AEMeasurable (fun X => ENNReal.ofReal (f X)) (sampleLaw Q H C D) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable
    rw [lintegral_draws_swap hfm]
    change (∫⁻ d, ∫⁻ x, ∫⁻ ξ, ∫⁻ w, ENNReal.ofReal (f (x,d,w,ξ))
      ∂marksLaw H C D ∂offsetLaw ∂Q.M t ∂auxiliaryLaw H) ≤ _
    rw [hm]
    refine le_trans (le_of_eq ?_) hc
    unfold CodingChainChargeSpec.meanCharge
    apply lintegral_congr_ae
    filter_upwards [auxiliaryLaw_support H] with d hd
    have hd₀ := auxiliaryFactor_pos hd
    have he : positiveScale d = ⟨d, hd₀⟩ := Subtype.ext (positiveScale_val hd₀)
    simp only [dite_eq_left hd₀, f, messageTerm, he]
  have hfI : Integrable f (sampleLaw Q H C D) :=
    ⟨hf, (hasFiniteIntegral_iff_ofReal hnn).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfI hnn] at hle
  have hK : 0 ≤ s.K₀ := ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg (by norm_num) (zero_le_one.trans s.M₀_ge_one)) hK)).mp hle

open private measurable_retainedResidual from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingResidual
open private readable_completed from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingChainCharge

private theorem residual_bound {P : PrefixModel Ω} {O : Observable P} {O' : Observable Q}
    {η : ℝ} (s : Seed O η)
    {H : ℕ} {C D : ℝ} (b : ℕ+) (hθ : 0 < markProbability H D)
    (hp : CodingVersionsSpec.PoolReadable H C)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw]
    (hY : Measurable[Q.toPrefixData.completedSpace] s.Y)
    (hc : (∫ x, ∫ d : ℕ, ∫ w, ∫ ξ,
      if hd : 0 < d then
        let a : ℕ+ := ⟨d, hd⟩
        selectionWeight Q H C D w b a s.n (upperSample Q b a x) *
          CodingResidualSpec.retainedResidual O' H C w b a ξ s.rho s.Y x
      else 0 ∂offsetLaw ∂marksLaw H C D ∂auxiliaryLaw H ∂CodingResidualSpec.seedLaw Q)
      ≤ (s.n : ℝ) * η) :
    Integrable (residualTerm (O' := O') s H C D b) (sampleLaw Q H C D) ∧
      (∫ X, residualTerm (O' := O') s H C D b X ∂sampleLaw Q H C D) ≤ (s.n : ℝ) * η := by
  letI : IsProbabilityMeasure (Q.M CodingResidualSpec.unitCutoff) := Q.probability _
  letI : IsProbabilityMeasure (sampleLaw Q H C D) := inferInstanceAs
    (IsProbabilityMeasure ((Q.M CodingResidualSpec.unitCutoff).prod
      ((auxiliaryLaw H).prod ((marksLaw H C D).prod offsetLaw))))
  let f := residualTerm (O' := O') s H C D b
  have hs : Measurable[Q.toPrefixData.completedSpace.prod inferInstance] f := by
    refine measurable_sample_fixed (Q := Q) (fun d X => f (X.1, d, X.2)) (fun d => ?_) (fun _ => rfl)
    let a := positiveScale d
    let X := Ω × Marks H C × ℝ
    let m := Q.toPrefixData.completedSpace.prod
      (inferInstance : MeasurableSpace (Marks H C × ℝ))
    have hx : Measurable[m, Q.toPrefixData.completedSpace] (Prod.fst : X → Ω) := measurable_fst
    have hw : Measurable[m] (fun z : X => z.2.1) := measurable_fst.comp measurable_snd
    have hξ : Measurable[m] (fun z : X => z.2.2) := measurable_snd.comp measurable_snd
    have hz : Measurable[m] (fun z : X => Q.z (upperSample Q b a z.1)) :=
      ((Q.measurable_z.comp (Q.measurable_D (b * a))).mono
        (fun _ hs => hs.nullMeasurableSet) le_rfl).comp hx
    exact (measurable_selectionWeight b a s.n hz hw).mul
      (measurable_retainedResidual O' H C b a hp hx hw hξ s.rho
        (CodingWeight.measurable_weight s.π₀ s.wIn) s.Y)
  have hf : AEStronglyMeasurable f (sampleLaw Q H C D) :=
    sample_completed_measurable (Q := Q) (CodingModel.prefix_absolutelyContinuous _ _) hs
  let R := fun (i : Fin s.n) x => word O' s.n x i - s.Y x i
  have hR (i : Fin s.n) (x : Ω) : |R i x| ≤ 2 := by
    exact (abs_sub _ _).trans ((add_le_add
      ((CodingObservable.letter_properties O' (i.val : ℤ)).2.2 x) (s.word_bound x i)).trans_eq
        (by norm_num))
  have hce (i : Fin s.n) : ∀ᵐ x ∂CodingResidualSpec.seedLaw Q,
      (CodingResidualSpec.seedLaw Q)[(fun x => |R i x| ^ 2) | CodingResidualSpec.initial Q H] x ≤ 4 :=
    condExp_le_nonneg_const (by norm_num) (Eventually.of_forall fun x =>
      (pow_le_pow_left₀ (abs_nonneg _) (hR i x) 2).trans_eq (by norm_num))
  have hfixed (d : ℕ+) : ∀ᵐ x ∂Q.M CodingResidualSpec.unitCutoff, ∀ (w : Marks H C) ξ,
      (CodingResidualSpec.retainedResidual O' H C w b d ξ s.rho s.Y x) ∈
        Set.Icc 0 ((s.n : ℝ) * (s.M₀ * 4)) := by
    apply ae_seedLaw_iff.mp
    filter_upwards [CodingResidual.conditionalResidual O' H b d s.n s.Y hY s.word_bound,
      ae_all_iff.mpr hce] with x hx hc
    intro w ξ
    let y := upperSample Q b d x
    let L := scoreLevels Q H C w y ξ
    let ρ := fun i : Fin s.n => s.rho (Q.z x + (i.val : ProfiniteInt))
    let J := fun (i : Fin s.n) r => retainedIndicator Q H C w b d i y ξ r
    let a := fun (i : Fin s.n) r => CodingResidualSpec.groupIncrement O' H C w b d ξ (R i) x r
    have ha (i : Fin s.n) r : 0 ≤ a i r := (hx C w ξ i).2.1 r
    have htotal (i : Fin s.n) : ∑ r ∈ L, a i r ≤ 4 :=
      (hx C w ξ i).2.2.trans (hc i)
    change (∑ i, ∑ r ∈ L, ρ i * J i r * a i r) ∈ Set.Icc _ _
    refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (s.weight_bounds _).1 (retained_bounds Q H C w b d i y ξ r).1)
        (ha i r), ?_⟩
    calc
      _ ≤ ∑ i : Fin s.n, ∑ r ∈ L, s.M₀ * a i r := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => ?_
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (s.weight_bounds _).1
            (retained_bounds Q H C w b d i y ξ r).2).trans (s.weight_bounds _).2) (ha i r)
      _ = ∑ i : Fin s.n, s.M₀ * ∑ r ∈ L, a i r := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ _ : Fin s.n, s.M₀ * 4 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (htotal i) (zero_le_one.trans s.M₀_ge_one)
      _ = _ := by simp
  let U := (max 1 (markProbability H D)⁻¹) ^ (offsets s.n).card
  have hI : Integrable f (sampleLaw Q H C D) := by
    refine Integrable.of_bound hf (U * ((s.n : ℝ) * (s.M₀ * 4))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr hfixed)] with X hX
    let d := positiveScale X.2.1
    let y := upperSample Q b d X.1
    let w := X.2.2.1
    let ξ := X.2.2.2
    let W := selectionWeight Q H C D w b d s.n y
    let e := CodingResidualSpec.retainedResidual O' H C w b d ξ s.rho s.Y X.1
    have he : e ∈ Set.Icc 0 ((s.n : ℝ) * (s.M₀ * 4)) := hX d w ξ
    have hW₀ : 0 ≤ W := selectionWeight_nonneg Q hθ.le w b d s.n y
    have hW₁ : W ≤ U := selectionWeight_le Q hθ w b d s.n y
    change ‖W * e‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW₀ he.1)]
    exact mul_le_mul hW₁ he.2 he.1 (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  refine ⟨hI, ?_⟩
  rw [integral_draws hI]
  let F : Ω → ℝ := fun x => ∫ d, ∫ w, ∫ ξ, f (x, d, w, ξ)
    ∂offsetLaw ∂marksLaw H C D ∂auxiliaryLaw H
  have hFa : AEStronglyMeasurable F (Q.M CodingResidualSpec.unitCutoff) := by
    letI : IsProbabilityMeasure (Q.M ⟨1, zero_lt_one⟩) := Q.probability _
    apply hI.integral_prod_left.aestronglyMeasurable.congr
    filter_upwards [hI.prod_right_ae] with x hx
    rw [integral_prod _ hx]
    apply integral_congr_ae
    filter_upwards [hx.prod_right_ae] with d hd
    exact integral_prod _ hd
  let p := completedPrefix_preserving (P := Q) CodingResidualSpec.unitCutoff
  have he : (∫ x, F x ∂CodingResidualSpec.seedLaw Q) =
      ∫ x, F x ∂Q.M CodingResidualSpec.unitCutoff := by
    have hmap : @Measure.map Ω Ω Q.toPrefixData.completedSpace mΩ id
        (CodingResidualSpec.seedLaw Q) = Q.M CodingResidualSpec.unitCutoff :=
      @MeasurePreserving.map_eq Ω Ω Q.toPrefixData.completedSpace mΩ id _ _ p
    have hfmap : AEStronglyMeasurable F (@Measure.map Ω Ω Q.toPrefixData.completedSpace
        mΩ id (CodingResidualSpec.seedLaw Q)) := hmap.symm ▸ hFa
    have hp : @AEMeasurable Ω Ω mΩ Q.toPrefixData.completedSpace id
        (CodingResidualSpec.seedLaw Q) :=
      @Measurable.aemeasurable Ω Ω Q.toPrefixData.completedSpace mΩ
        id (CodingResidualSpec.seedLaw Q)
        (@MeasurePreserving.measurable Ω Ω Q.toPrefixData.completedSpace mΩ id _ _ p)
    have he' := @integral_map Ω ℝ _ _ Q.toPrefixData.completedSpace
      (CodingResidualSpec.seedLaw Q) Ω mΩ id hp F hfmap
    exact he'.symm.trans (congrArg (fun (μ : Measure Ω) => ∫ x, F x ∂μ) hmap)
  change (∫ x, F x ∂Q.M CodingResidualSpec.unitCutoff) ≤ _
  rw [← he]
  refine le_trans (le_of_eq ?_) hc
  apply integral_congr_ae
  exact Eventually.of_forall fun x => integral_congr_ae (by
    filter_upwards [auxiliaryLaw_support H] with d hd
    have hd₀ := auxiliaryFactor_pos hd
    have hpos : positiveScale d = ⟨d, hd₀⟩ := Subtype.ext (positiveScale_val hd₀)
    simp only [dite_eq_left hd₀, f, residualTerm, hpos])

private theorem hit_range {n : ℕ} {H : ℕ} {C : ℝ} (w : Marks H C)
    (b d : ℕ+) (i : Fin n) (y : Ω) (ξ r : ℝ) :
    hitIndicator Q H C w b d i y ξ r ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hitIndicator
  split <;> norm_num

private theorem measurable_fixed_hit {H : ℕ} {C : ℝ} {n : ℕ}
    (b d : ℕ+) (i : Fin n) (hp : CodingVersionsSpec.PoolReadable H C)
    (g : Ω × Marks H C × ℝ → ℝ)
    (hg : Measurable[Q.toPrefixData.completedSpace.prod inferInstance] g) :
    Measurable[Q.toPrefixData.completedSpace.prod inferInstance]
      (fun X : Ω × Marks H C × ℝ =>
        hitIndicator Q H C X.2.1 b d i (upperSample Q b d X.1) X.2.2 (g X)) :=
  @measurable_hit Ω mΩ Q (Ω × Marks H C × ℝ)
    (Q.toPrefixData.completedSpace.prod inferInstance) H C b d n i _ _ _ _
    (measurable_fixed_upper b d) (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd) hg hp

private theorem integrable_origin {H : ℕ} {C D : ℝ}
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw] (hθ : 0 < markProbability H D)
    (O : Observable Q) (s : SeedEnergyData) (b : ℕ+)
    (hp : CodingVersionsSpec.PoolReadable H C) :
    Integrable (fun X : Draw Ω H C =>
      let y := upperSample Q b (positiveScale X.2.1) X.1
      originWeight H C D b.val (Q.z y) X.2.2.1 *
        s.rho (Q.z X.1) * originEnergy O H C X.2.2.1 b y X.2.2.2) (sampleLaw Q H C D) := by
  let t : SeedEnergyData := { s with n := 1, n_pos := by decide }
  let i : Fin t.n := ⟨0, Nat.zero_lt_one⟩
  have hi := selection_integrable hθ O t b i
    (fun d w y ξ r => hitIndicator Q H C w b d i y ξ r) hp
    (fun d g hg => measurable_fixed_hit b d i hp g hg)
    (fun d w y ξ r => hit_range w b d i y ξ r)
  have hsingleton : offsets t.n = {0} := by
    ext j
    simp only [offsets, Finset.mem_Ico, t, Nat.cast_one, Finset.mem_singleton]
    omega
  have hWi (d : ℕ+) w y : selectionWeight Q H C D w b d t.n y =
      CodingHitsSpec.originWeight H C D b.val (Q.z y) w := by
    unfold selectionWeight CodingHitsSpec.rowWeight
    rw [hsingleton, Finset.prod_singleton, CodingHits.hitWeightZero]
  convert hi using 1
  funext X
  dsimp only
  rw [hWi]
  have hA := CodingSelections.targetEnergy_zero O H C X.2.2.1 b (positiveScale X.2.1) i
    (upperSample Q b (positiveScale X.2.1) X.1) X.2.2.2 rfl
  rw [← hA]
  simp only [targetEnergy, show i.val = 0 from rfl, Nat.cast_zero, add_zero]
  rfl

private theorem charged_measurable {H : ℕ} {C D : ℝ} (O : Observable Q)
    (s : SeedEnergyData) (b : ℕ+) :
    CodingVersionsSpec.PoolReadable H C →
    Measurable[Q.toPrefixData.completedSpace.prod inferInstance]
      (fun X : Draw Ω H C => chargedEnergy O H C D b (positiveScale X.2.1)
        s.rho X.1 X.2.2.1 X.2.2.2) := by
  classical
  intro hp
  let f := fun X : Draw Ω H C =>
    chargedEnergy O H C D b (positiveScale X.2.1) s.rho X.1 X.2.2.1 X.2.2.2
  refine measurable_sample_fixed (Q := Q) (f := f)
    (fun d X => chargedEnergy O H C D b (positiveScale d) s.rho X.1 X.2.1 X.2.2)
    (fun d => ?_) (fun _ => rfl)
  let d' := positiveScale d
  let X := Ω × Marks H C × ℝ
  let m := Q.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace (Marks H C × ℝ))
  let y := fun X : X => upperSample Q b d' X.1
  letI : MeasurableSpace X := m
  have hx : Measurable[m, Q.toPrefixData.completedSpace] (Prod.fst : X → Ω) := measurable_fst
  have hy : Measurable[m, CodingVersionsSpec.initial Q H] y := measurable_fixed_upper b d'
  have hw : Measurable[m] (fun X : X => X.2.1) := measurable_fst.comp measurable_snd
  have hξ : Measurable[m] (fun X : X => X.2.2) := measurable_snd.comp measurable_snd
  have hz : Measurable[m] (fun X : X => Q.z X.1) :=
    (Q.measurable_z.mono (fun _ h => h.nullMeasurableSet) le_rfl).comp hx
  have hN : Measurable[m] (fun X : X => (totalValuationAtLeastOne H C (Q.z X.1) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((CodingDraws.measurable_totalValuationAtLeastOne H C).comp hz)
  have hρ : Measurable[m] (fun X : X => s.rho (Q.z X.1)) :=
    (CodingWeight.measurable_weight s.π₀ s.wIn).comp hz
  have hcost (p : PoolPrime H C) :
      Measurable[m] (fun X : X => markCost O H C X.2.1 p (y X) X.2.2) := by
    have hfin : Measurable[m] (fun X : X =>
        ∑ r ∈ scoreLevels Q H C X.2.1 (y X) X.2.2,
          riskDrop O H C X.2.1 0 (y X) X.2.2 r *
            (if p ∈ groupPrimes Q H C X.2.1 (y X) X.2.2 r then 1 else 0)) :=
      @measurable_dropSum Ω mΩ Q X m O H C hp b d' 0 y _ _ hy hw hξ _
        (fun g hg => Measurable.ite (measurable_group_mem hy hw hξ hg hp p)
          measurable_const measurable_const)
    simpa only [markCost, Finset.sum_filter, mul_ite, mul_one, mul_zero] using hfin
  have hlower (p : PoolPrime H C) : MeasurableSet[m] {X : X |
      p ∈ lowerHits H C b.val (Q.z X.1)} := by
    simp only [lowerHits, CodingHitsSpec.eligiblePrimes, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.ofPred_and]
    exact (MeasurableSet.const _).inter
      (((ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet).preimage hz)
  have hsum (z : X) :
      (∑ p ∈ lowerHits H C b.val (Q.z z.1), markCost O H C z.2.1 p (y z) z.2.2 /
        markProbability H D) =
      ∑ p : PoolPrime H C, if p ∈ lowerHits H C b.val (Q.z z.1) then
        markCost O H C z.2.1 p (y z) z.2.2 / markProbability H D else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have he : (fun z : X => chargedEnergy O H C D b d' s.rho z.1 z.2.1 z.2.2) =
      fun z : X => (s.rho (Q.z z.1) / (totalValuationAtLeastOne H C (Q.z z.1) : ℝ)) *
        ∑ p : PoolPrime H C, if p ∈ lowerHits H C b.val (Q.z z.1) then
          markCost O H C z.2.1 p (y z) z.2.2 / markProbability H D else 0 := by
    funext z
    unfold chargedEnergy
    rw [hsum z]
  rw [he]
  exact (hρ.div hN).mul (Finset.measurable_sum _ fun p _ =>
    Measurable.ite (hlower p) ((hcost p).div_const _) measurable_const)

open private auxiliary_product prime_dvd_product from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap

private theorem charged_le_origin (ho : originBoundStatement.{v})
    {H : ℕ} {C D : ℝ}
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw] (hθ : 0 < markProbability H D)
    (O : Observable Q) (s : SeedEnergyData) (b : ℕ+)
    (hp : CodingVersionsSpec.PoolReadable H C)
    (hsep : Disjoint (pool H C) (auxiliaryPrimes H)) :
    chargedMean O s.rho H C D b ≤ originMean O s H C D b := by
  have hfixed (d : ℕ) : ∀ᵐ x ∂Q.M CodingResidualSpec.unitCutoff,
      d ∈ auxiliaryFactors H → ∀ w ξ,
        chargedEnergy O H C D b (positiveScale d) s.rho x w ξ ≤
          s.rho (Q.z x) * CodingHitsSpec.originWeight H C D b.val
            (Q.z (upperSample Q b (positiveScale d) x)) w *
              originEnergy O H C w b (upperSample Q b (positiveScale d) x) ξ := by
    by_cases hd : d ∈ auxiliaryFactors H
    · have hnd : ∀ p ∈ pool H C, ¬ p.val ∣ (positiveScale d).val := by
        rw [positiveScale_val (auxiliaryFactor_pos hd)]
        obtain ⟨S, hS, _, he⟩ := auxiliary_product hd
        intro p hp hdiv
        rw [← he] at hdiv
        exact Finset.disjoint_left.mp hsep hp (hS (prime_dvd_product.mp hdiv))
      exact (ho O s H C D b (positiveScale d) hθ hnd).mono fun _ hx _ w ξ => (hx w ξ).2
    · exact Eventually.of_forall fun _ h => (hd h).elim
  let μ := sampleLaw Q H C D
  let f := fun X : Draw Ω H C =>
    chargedEnergy O H C D b (positiveScale X.2.1) s.rho X.1 X.2.2.1 X.2.2.2
  let g := fun X : Draw Ω H C =>
    let y := upperSample Q b (positiveScale X.2.1) X.1
    originWeight H C D b.val (Q.z y) X.2.2.1 *
      s.rho (Q.z X.1) * originEnergy O H C X.2.2.1 b y X.2.2.2
  have hfg : f ≤ᵐ[μ] g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr hfixed),
      sample_ae_auxiliary (Q := Q) (H := H) (C := C) (D := D)] with X hX hd
    simpa only [f, g, mul_comm (s.rho (Q.z X.1)) (originWeight H C D b.val
      (Q.z (upperSample Q b (positiveScale X.2.1) X.1)) X.2.2.1)] using
      hX X.2.1 hd X.2.2.1 X.2.2.2
  have hnonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards [upper_ae (Q := Q) (H := H) (C := C) (D := D) b
      (CodingVersions.groupDrops O H)] with X hX
    unfold f chargedEnergy markCost
    exact mul_nonneg (div_nonneg (s.weight_bounds _).1 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun p _ => div_nonneg
        (Finset.sum_nonneg fun r _ => (hX C X.2.2.1 X.2.2.2).1 0 r) hθ.le)
  have hgi : Integrable g μ := integrable_origin hθ O s b hp
  have hfa : AEStronglyMeasurable f μ :=
    sample_completed_measurable (Q := Q) (CodingModel.prefix_absolutelyContinuous _ _)
      (charged_measurable O s b hp)
  have hfi : Integrable f μ := hgi.mono' hfa (by
    filter_upwards [hnonneg, hfg] with X h₁ h₂
    change 0 ≤ f X at h₁
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₁] using h₂)
  exact integral_mono_ae hfi hgi hfg

private theorem row_means_bound {P : PrefixModel Ω} {O : Observable P} {O' : Observable Q}
    {η : ℝ} (s : Seed O η) (h : Rescales P Q s.T₀.val s.T₀.property)
    (hl : ∀ j, letter O' j = letter O j) {H : ℕ} {C D : ℝ} (b : ℕ+)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw] (hθ : 0 < markProbability H D)
    (hpool : CodingVersionsSpec.PoolReadable H C)
    (hsmooth : ∀ d : ℕ+, d.val ∈ auxiliaryFactors H →
      ∀ p : Nat.Primes, p.val ∣ (b * d).val → (p.val : ℝ) ≤ H)
    (hY : Measurable[Q.toPrefixData.completedSpace] s.Y)
    (hm : Integrable (messageTerm s H C D b) (sampleLaw Q H C D))
    (hr : Integrable (residualTerm (O' := O') s H C D b) (sampleLaw Q H C D)) :
    ∑ i, targetMean O' (.ofSeed s) H C D b i ≤
      2 * (∫ X, messageTerm s H C D b X ∂sampleLaw Q H C D) +
      2 * (∫ X, residualTerm (O' := O') s H C D b X ∂sampleLaw Q H C D) +
      ∑ i : Fin s.n, ∑ k ∈ Finset.univ.erase i,
        ∫ X, collisionIntegrand (collisionSeed s O') H C D b i k X ∂sampleLaw Q H C D := by
  classical
  let t := SeedEnergyData.ofSeed s
  let μ := sampleLaw Q H C D
  let A := rowIntegrand O' t H C D b
  let B := collisionTerm O' t H C D b
  let m := messageTerm s H C D b
  let r := residualTerm (O' := O') s H C D b
  have hA (i : Fin s.n) : Integrable (A i) μ :=
    selection_integrable hθ O' t b i (fun d w y ξ u => hitIndicator Q H C w b d i y ξ u)
      hpool (fun d g hg => measurable_fixed_hit b d i hpool g hg)
      (fun d w y ξ u => hit_range w b d i y ξ u)
  have hB (i k : Fin s.n) : Integrable (B i k) μ := by
    have hI := selection_integrable hθ O' t b i
      (fun d w y ξ u => hitIndicator Q H C w b d i y ξ u * hitIndicator Q H C w b d k y ξ u)
      hpool (fun d g hg =>
        (measurable_fixed_hit b d i hpool g hg).mul (measurable_fixed_hit b d k hpool g hg))
      (fun d w y ξ u => by
        have hi := hit_range (Q := Q) w b d i y ξ u
        have hk := hit_range (Q := Q) w b d k y ξ u
        exact ⟨mul_nonneg hi.1 hk.1,
          (mul_le_of_le_one_right hi.1 hk.2).trans hi.2⟩)
    have he (X : Draw Ω H C) : B i k X =
        let d := positiveScale X.2.1
        let y := upperSample Q b d X.1
        let w := X.2.2.1
        let ξ := X.2.2.2
        selectionWeight Q H C D w b d t.n y * t.rho (Q.z X.1 + (i.val : ProfiniteInt)) *
          ∑ u ∈ scoreLevels Q H C w y ξ,
            targetDrop O' H C w b d i y ξ u *
              (hitIndicator Q H C w b d i y ξ u * hitIndicator Q H C w b d k y ξ u) := by
      simp only [B, collisionTerm, mul_assoc]
    exact hI.congr (Eventually.of_forall fun X => (he X).symm)
  have hfixed (d : ℕ+) : ∀ᵐ x ∂Q.M CodingResidualSpec.unitCutoff,
      d.val ∈ auxiliaryFactors H → ∀ (w : Marks H C) ξ (i : Fin s.n) u,
        targetDrop O' H C w b d i (upperSample Q b d x) ξ u ≤
          2 * CodingResidualSpec.groupIncrement O' H C w b d ξ (fun x => s.Y x i) x u +
          2 * CodingResidualSpec.groupIncrement O' H C w b d ξ
            (fun x => word O' s.n x i - s.Y x i) x u := by
    by_cases hd : d.val ∈ auxiliaryFactors H
    · apply ae_seedLaw_iff.mp
      filter_upwards [CodingResidual.incrementIdentification O' H b d s.n (hsmooth d hd),
        CodingResidual.conditionalResidual O' H b d s.n s.Y hY s.word_bound] with x hi hr
      intro _ w ξ i u
      rw [hi C w ξ u i]
      exact (hr C w ξ i).1 u
    · exact Eventually.of_forall fun _ h => (hd h).elim
  have hpoint : ∀ᵐ X ∂μ,
      ∑ i, A i X ≤ 2 * m X + 2 * r X +
        ∑ i : Fin s.n, ∑ k ∈ Finset.univ.erase i, B i k X := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr hfixed),
      sample_ae_auxiliary (Q := Q) (H := H) (C := C) (D := D),
      upper_ae (Q := Q) (H := H) (C := C) (D := D) b (CodingVersions.groupDrops O' H)] with
      X hX hd hdrop
    have hd' : (positiveScale X.2.1).val ∈ auxiliaryFactors H := by
      rwa [positiveScale_val (auxiliaryFactor_pos hd)]
    apply (row_le_retained_add_collisions O' t hθ.le b X (hdrop C X.2.2.1 X.2.2.2).1).trans
    exact add_le_add_left
      (retained_le_split s h hl hθ.le b X (hX _ hd' X.2.2.1 X.2.2.2)) _
  have hsumB (i : Fin s.n) : Integrable (fun X => ∑ k ∈ Finset.univ.erase i, B i k X) μ :=
    integrable_finsetSum _ fun k _ => hB i k
  have hmr : Integrable (fun X => 2 * m X + 2 * r X) μ := (hm.const_mul 2).add (hr.const_mul 2)
  have hagg := integral_mono_ae (integrable_finsetSum _ (fun i _ => hA i))
    (hmr.add (integrable_finsetSum _ (fun i _ => hsumB i))) hpoint
  have hleft : (∫ X, ∑ i : Fin s.n, A i X ∂μ) = ∑ i : Fin s.n, ∫ X, A i X ∂μ :=
    integral_finsetSum _ fun i _ => hA i
  have hright : (∫ X, (2 * m X + 2 * r X) + ∑ i : Fin s.n, ∑ k ∈ Finset.univ.erase i, B i k X ∂μ) =
      (∫ X, 2 * m X + 2 * r X ∂μ) + ∫ X, ∑ i : Fin s.n, ∑ k ∈ Finset.univ.erase i, B i k X ∂μ :=
    integral_add' hmr (integrable_finsetSum _ fun i _ => hsumB i)
  have hsmall : (∫ X, 2 * m X + 2 * r X ∂μ) =
      2 * (∫ X, m X ∂μ) + 2 * (∫ X, r X ∂μ) := by
    rw [integral_add (hm.const_mul 2) (hr.const_mul 2), integral_const_mul, integral_const_mul]
  change (∫ X, ∑ i : Fin s.n, A i X ∂μ) ≤
    (∫ X, (2 * m X + 2 * r X) + ∑ i : Fin s.n, ∑ k ∈ Finset.univ.erase i, B i k X ∂μ) at hagg
  rw [hleft, hright, hsmall, integral_finsetSum _ (fun i _ => hsumB i)] at hagg
  have hInner (i : Fin s.n) :
      (∫ X, ∑ k ∈ Finset.univ.erase i, B i k X ∂μ) =
        ∑ k ∈ Finset.univ.erase i, ∫ X, B i k X ∂μ :=
    integral_finsetSum _ fun k _ => hB i k
  simp only [hInner] at hagg
  exact hagg

open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins

theorem energy_conditional
    (horigin : originBoundStatement.{v}) (hcenter : centeredEnergyStatement.{v})
    (hcollision : collisionStatement.{v}) : energyStatement.{v} := by
  classical
  intro Ω mΩ P O η s
  obtain ⟨Q, hscale, _⟩ := CodingScale.rescale P s.T₀.val s.T₀.property
  obtain ⟨O', hV, hχ, hletter, _⟩ := hscale.observable O
  refine ⟨Q, hscale, O', hV, hχ, hletter, ?_⟩
  intro C D hD hCD ε hε
  let t := SeedEnergyData.ofSeed s
  let δ := ε / (2 * (s.n : ℝ))
  have hn : 0 < (s.n : ℝ) := by exact_mod_cast s.n_pos
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hn)
  have hcoll : ∀ᶠ H : ℕ in atTop, ∀ (i k : Fin s.n), i ≠ k → ∀ b : ℕ+,
      AdmissibleMultiplier H C b.val →
      |∫ X, collisionIntegrand (collisionSeed s O') H C D b i k X ∂sampleLaw Q H C D| ≤ δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases h : i = k
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    · exact (hcollision (collisionSeed s O') i k h C D hD hCD δ hδ).mono fun _ hb _ => hb
  have hY : Measurable[Q.toPrefixData.completedSpace] s.Y := by
    rw [hscale.completed]
    exact readable_completed
      (sup_le (CodingModel.information_le_completed P.toPrefixData s.F₀)
        (Measurable.comap_le (readable_completed le_rfl s.message_readable))) s.decoder_readable
  filter_upwards [CodingBins.validDraws C D hD hCD, CodingBins.separatedPrimes C D hD hCD s.primes,
    logHeight_atTop.eventually_gt_atTop 1, CodingResidual.eventually_smooth_multiplier C D hD hCD,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop s.F₀,
    CodingChainCharge.chainCharge O s C D hD hCD,
    CodingResidual.weightedResidual O' s.π₀ s.wIn s.F₀ η s.M₀ s.n s.Y
      s.divisor_primes s.primes_le s.weight_bounds hY s.word_bound s.n_pos
      (normalized_weightedError s hscale hletter) C D hD hCD,
    hcenter O' t C D hD hCD (ε / 2) (by linarith), hcoll] with
    H hvalid hsep hL hsmooth hF hm hr hcent hcoll
  intro b hb
  letI : IsProbabilityMeasure (auxiliaryLaw H) := hvalid.2.2.2.2.2.1
  letI : IsProbabilityMeasure (singleMarkLaw H D) := hvalid.2.2.2.2.2.2.1
  letI : IsProbabilityMeasure (marksLaw H C D) := by unfold marksLaw; infer_instance
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  have hpool : CodingVersionsSpec.PoolReadable H C :=
    fun p hp => by exact_mod_cast hsep.2.2 p (Finset.mem_union_left _ hp)
  have hθ : 0 < markProbability H D := log_large hL
  obtain ⟨hmi, hmb⟩ := message_bound s hscale b hθ.le hF (hm b hb)
  obtain ⟨hri, hrb⟩ := residual_bound s b hθ hpool hY (hr b hb)
  have hsum := row_means_bound s hscale hletter b hθ hpool (fun d hd => hsmooth b d hb hd) hY hmi hri
  have hpair (i : Fin s.n) :
      ∑ k ∈ Finset.univ.erase i, ∫ X, collisionIntegrand (collisionSeed s O') H C D b i k X
        ∂sampleLaw Q H C D ≤ ε / 2 := by
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase i, δ := Finset.sum_le_sum fun k hk =>
        le_of_abs_le (hcoll i k (Ne.symm (Finset.ne_of_mem_erase hk)) b hb)
      _ ≤ (s.n : ℝ) * δ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hδ.le
        have hcard := Finset.card_le_univ (Finset.univ.erase i)
        rw [Fintype.card_fin] at hcard
        exact_mod_cast hcard
      _ = _ := by dsimp [δ]; field_simp
  have htot : ∑ i : Fin s.n, ∑ k ∈ Finset.univ.erase i,
      ∫ X, collisionIntegrand (collisionSeed s O') H C D b i k X ∂sampleLaw Q H C D ≤
        (s.n : ℝ) * (ε / 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s.n))) (fun i _ => hpair i)
  apply (charged_le_origin horigin hθ O' t b hpool hsep.1).trans
  refine finish_bound s.n_pos (targetMean O' t H C D b) (hcent b hb) ?_ s.entropy_le
    (zero_le_one.trans s.M₀_ge_one)
  refine hsum.trans ?_
  calc
    _ ≤ 2 * (2 * s.M₀ * s.K₀) + 2 * ((s.n : ℝ) * η) + (s.n : ℝ) * (ε / 2) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hmb (by norm_num))
        (mul_le_mul_of_nonneg_left hrb (by norm_num))) htot
    _ = _ := by unfold Seed.K₀; ring

end
end OrdinaryV89.CodingEnergy

universe v8_closure_387dde52bfb2edaf_u0
theorem _root_.«OrdinaryV89».«CodingEnergy».«energy» : _root_.«OrdinaryV89».«CodingEnergySpec».«energyStatement».{v8_closure_387dde52bfb2edaf_u0} :=
  @_root_.«OrdinaryV89».«CodingEnergy».«energy_conditional».{v8_closure_387dde52bfb2edaf_u0} (@_root_.«OrdinaryV89».«CodingCenterEnergy».«originBound».{v8_closure_387dde52bfb2edaf_u0}) (@_root_.«OrdinaryV89».«CodingCenterEnergy».«centeredEnergy».{v8_closure_387dde52bfb2edaf_u0}) (@_root_.«OrdinaryV89».«CodingCollisions».«collision».{v8_closure_387dde52bfb2edaf_u0})
