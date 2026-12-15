import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCenterEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSelections
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingCenterEnergy

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingHitsSpec CodingSelectionsSpec CodingCenterEnergySpec

noncomputable section
open Classical

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private divides_local preimage_divides from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior
open private haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private shift_dilate z_shift_nat from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter

universe v

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}

private theorem originPrimes_upper (H : ℕ) (C : ℝ) (b d : ℕ+)
    (hd : ∀ p ∈ pool H C, ¬ p.val ∣ d.val) (x : Ω) :
    originPrimes H C b.val (P.z (upperSample P b d x)) =
      lowerHits H C b.val (P.z x) := by
  ext p
  simp only [originPrimes, lowerHits, eligiblePrimes, Finset.mem_filter, Finset.mem_univ,
    true_and, upperSample, P.dilate_z]
  rw [show (((b * d : ℕ+) : ℕ) : ProfiniteInt) * P.z x =
    ApDivisionSpec.multiply (b.val * d.val) (P.z x) by rfl,
    preimage_divides]
  constructor
  · rintro ⟨hb, hp | hp⟩
    · exact False.elim ((p.val.property.dvd_mul.mp hp).elim hb (hd p.val p.property))
    · exact ⟨hb, hp⟩
  · exact fun h => ⟨h.1, Or.inr h.2⟩

private theorem lowerHits_card (H : ℕ) (C : ℝ) (b : ℕ) (z : ProfiniteInt)
    (hz : ∀ p : Nat.Primes, z p ≠ 0) :
    (lowerHits H C b z).card ≤ totalValuationAtLeastOne H C z := by
  refine le_trans ?_ (le_max_right _ _)
  rw [Finset.card_eq_sum_ones, totalValuation]
  calc
    _ ≤ ∑ p ∈ lowerHits H C b z, valuationNat p.val z := Finset.sum_le_sum fun p hp => ?_
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hpdiv := (Finset.mem_filter.mp hp).2
  have h := (ApPadic.valuationResidue p.val.val (z p.val) 1).2
    ((divides_local p.val z).1 hpdiv)
  rw [CodingDraws.valuationNatCorrect p.val z (hz p.val)] at h
  exact_mod_cast h

private theorem groupPrimes_pos {H : ℕ} {C : ℝ} {w : Marks H C}
    {y : Ω} {ξ s : ℝ} {p : PoolPrime H C}
    (hp : p ∈ groupPrimes P H C w y ξ s) : 0 < w p := by
  unfold groupPrimes at hp
  split at hp
  · exact (Finset.mem_filter.mp hp).2.1
  · simp at hp

private theorem originEnergy_bounds (O : Observable P) (H : ℕ) (C : ℝ)
    (w : Marks H C) (b : ℕ+) (y : Ω) (ξ : ℝ)
    (h₀ : ∀ s, 0 ≤ riskDrop O H C w 0 y ξ s)
    (h₁ : (∑ s ∈ scoreLevels P H C w y ξ, riskDrop O H C w 0 y ξ s) ≤ 1) :
    originEnergy O H C w b y ξ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun s _ => ?_), le_trans (Finset.sum_le_sum (fun s _ => ?_)) h₁⟩
  · split <;> simp [h₀ s]
  · split <;> simp [h₀ s]

private theorem markCost_le_originEnergy (O : Observable P) (H : ℕ) (C : ℝ)
    (w : Marks H C) (b : ℕ+) (y : Ω) (ξ : ℝ) (p : PoolPrime H C)
    (hp : p ∈ originPrimes H C b.val (P.z y))
    (h₀ : ∀ s, 0 ≤ riskDrop O H C w 0 y ξ s) :
    markCost O H C w p y ξ ≤
      (if 0 < w p then (1 : ℝ) else 0) * originEnergy O H C w b y ξ := by
  unfold markCost
  by_cases hw : 0 < w p
  · simp only [hw, ite_true, one_mul, originEnergy, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro s _
    split_ifs with hs hJ
    · simp
    · exact False.elim (hJ ⟨p, Finset.mem_inter.mpr ⟨hs, hp⟩⟩)
    · simpa using h₀ s
    · simp
  · simp only [hw, ite_false, zero_mul]
    have he : ((scoreLevels P H C w y ξ).filter
        (fun s => p ∈ groupPrimes P H C w y ξ s)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact hw (groupPrimes_pos (Finset.mem_filter.mp hs).2)
    rw [he, Finset.sum_empty]

theorem originBound : originBoundStatement := by
  intro Ω mΩ P O s H C D b d hθ hd
  let μ := P.M CodingRecenterSpec.unitCutoff
  have hgroup := (CodingModel.prefix_absolutelyContinuous P.toPrefixData
    CodingRecenterSpec.unitCutoff).ae_le
      ((CodingObservable.dilation_nonsingular P (b * d)).ae (CodingVersions.groupDrops O H))
  have hnz : ∀ᵐ x ∂μ, ∀ p : Nat.Primes, P.z x p ≠ 0 := by
    have hh : ∀ᵐ z : ProfiniteInt ∂ProfiniteInt.haar, ∀ p : Nat.Primes, z p ≠ 0 :=
      CodingDraws.translatedCoordinatesNonzero.mono fun z hz p => by simpa using hz 0 p
    rw [← haar_map P.toPrefixData CodingRecenterSpec.unitCutoff,
      ae_map_iff P.measurable_z.aemeasurable] at hh
    · exact hh
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun p : Nat.Primes =>
        ((continuous_apply p).measurable (measurableSet_singleton 0)).compl
  filter_upwards [hgroup, hnz] with x hx hz w ξ
  let y := upperSample P b d x
  let A := originEnergy O H C w b y ξ
  let S := lowerHits H C b.val (P.z x)
  let N : ℝ := totalValuationAtLeastOne H C (P.z x)
  let θ := markProbability H D
  obtain ⟨h₀, h₁, _⟩ := hx C w ξ
  have hA : A ∈ Icc (0 : ℝ) 1 := originEnergy_bounds O H C w b y ξ (h₀ 0) (h₁ 0)
  refine ⟨hA, ?_⟩
  have hS : originPrimes H C b.val (P.z y) = S := originPrimes_upper H C b d hd x
  have hr := (s.weight_bounds (P.z x)).1
  change 0 ≤ s.rho (P.z x) at hr
  change s.rho (P.z x) / N * (∑ p ∈ S, markCost O H C w p y ξ / θ) ≤
    s.rho (P.z x) * markAverage D w (originPrimes H C b.val (P.z y)) * A
  rw [hS]
  by_cases he : S = ∅
  · simp [he, markAverage, mul_nonneg hr hA.1]
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have hN : (S.card : ℝ) ≤ N := Nat.cast_le.mpr (lowerHits_card H C b.val (P.z x) hz)
  let f : PoolPrime H C → ℝ := fun p => (if 0 < w p then 1 else 0) / θ
  have hf : ∀ p, 0 ≤ f p := fun p => div_nonneg (by split <;> norm_num) hθ.le
  have hsum : (∑ p ∈ S, markCost O H C w p y ξ / θ) ≤ (∑ p ∈ S, f p) * A := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    have h := div_le_div_of_nonneg_right
      (markCost_le_originEnergy O H C w b y ξ p (hS ▸ hp) (h₀ 0)) hθ.le
    convert h using 1
    dsimp [A, f]
    ring
  rw [markAverage, ite_eq_right he]
  change _ ≤ s.rho (P.z x) * ((∑ p ∈ S, f p) / S.card) * A
  calc
    _ ≤ s.rho (P.z x) / N * ((∑ p ∈ S, f p) * A) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hr (hcard.le.trans hN))
    _ ≤ s.rho (P.z x) / (S.card : ℝ) * ((∑ p ∈ S, f p) * A) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hr hcard hN)
        (mul_nonneg (Finset.sum_nonneg fun p _ => hf p) hA.1)
    _ = _ := by ring

private theorem zero_mem_offsets {n : ℕ} (hn : 0 < n) : 0 ∈ offsets n := by
  simp [offsets, hn]

private theorem zero_mem_centeredOffsets {n : ℕ} (i : Fin n) :
    0 ∈ centeredOffsets n i.val := by
  refine Finset.mem_map.mpr ⟨(i.val : ℤ), Finset.mem_Ico.mpr ⟨by positivity, ?_⟩, ?_⟩
  · exact_mod_cast i.isLt
  · simp

private theorem shift_hitPrimes (H : ℕ) (C : ℝ) (b d : ℕ+) (z : ProfiniteInt)
    (i : ℕ) (j : ℤ) :
    hitPrimes H C b.val d.val
        (z + (((i : ℤ) * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt))
        (j - (i : ℤ)) = hitPrimes H C b.val d.val z j := by
  ext p
  rw [CodingHits.memHitPrimes, CodingHits.memHitPrimes]
  rw [show z + (((i : ℤ) * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt) +
      (((j - (i : ℤ)) * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt) =
        z + ((j * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt) by push_cast; ring]

private theorem recentered_rowWeight (H : ℕ) (C D : ℝ) (b d : ℕ+) (z : ProfiniteInt)
    (w : Marks H C) (n i : ℕ) :
    rowWeight H C D b.val d.val
        (z + (((i : ℤ) * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt))
        (centeredOffsets n i) w =
      rowWeight H C D b.val d.val z (offsets n) w := by
  simp only [rowWeight, centeredOffsets, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro j _
  change markAverage D w (hitPrimes H C b.val d.val _ (j - (i : ℤ))) = _
  rw [shift_hitPrimes]
  rfl

private theorem recenteredEnergy (O : Observable P) (H : ℕ) (C : ℝ)
    (b d : ℕ+) {n : ℕ} (i : Fin n) (hH : 0 < H) :
    ∀ᵐ x ∂P.M CodingRecenterSpec.unitCutoff,
      ∀ (w : Marks H C) (ξ : ℝ), ξ ∈ Ico 0 1 →
        ¬ CodingRecenterSpec.wrap P H i.val x ξ →
        targetEnergy O H C w b d i (upperSample P b d x) ξ =
          originEnergy O H C w b (upperSample P b d (shift P (i.val : ℤ) x))
            (Int.fract (ξ + CodingRecenterSpec.offsetIncrement P H i.val x)) := by
  filter_upwards [CodingRecenter.recenteredRisk O H (b * d) i.val hH,
    CodingRisk.prefix_ae_u_pos P CodingRecenterSpec.unitCutoff] with x hx hu w ξ hξ hw
  let y := upperSample P b d x
  let k : ℤ := (i.val : ℤ) * ((b * d : ℕ+).val : ℤ)
  let y' := shift P k y
  let ξ' := Int.fract (ξ + CodingRecenterSpec.offsetIncrement P H i.val x)
  have ht := CodingRecenter.windowTranslation P H C (b * d) i.val w x ξ hH hu hξ hw
  have hdy : y' = upperSample P b d (shift P (i.val : ℤ) x) := ht.1
  have hlevel : scoreLevels P H C w y' ξ' = scoreLevels P H C w y ξ := by
    have ho : orderedScores P H C w y' ξ' = orderedScores P H C w y ξ := ht.2.2.2.2.2.1
    simpa [orderedScores] using congrArg List.toFinset ho
  have hk : k = (i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ) := by
    simp [k, mul_assoc]
  have hkn : k = (i.val * (b * d : ℕ+).val : ℕ) := by simp [k]
  have hz : P.z y' =
      P.z y + (((i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt) := by
    change P.z (shift P k y) = _
    rw [← hk, hkn, z_shift_nat]
    norm_cast
  have hhits : hitPrimes H C b.val d.val (P.z y) (i.val : ℤ) =
      originPrimes H C b.val (P.z y') := by
    rw [← CodingHits.hitPrimesZero H C b.val d.val, hz]
    simpa using (shift_hitPrimes H C b d (P.z y) i.val (i.val : ℤ)).symm
  change targetEnergy O H C w b d i y ξ = originEnergy O H C w b
    (upperSample P b d (shift P (i.val : ℤ) x)) ξ'
  rw [← hdy, targetEnergy, originEnergy, hlevel]
  apply Finset.sum_congr rfl
  intro l _
  have hdrop : targetDrop O H C w b d i y ξ l = riskDrop O H C w 0 y' ξ' l := by
    unfold targetDrop
    rw [← hk]
    exact (hx C w ξ hξ hw l).2
  have hg : groupPrimes P H C w y' ξ' l = groupPrimes P H C w y ξ l := ht.2.2.2.2.2.2 l
  rw [hdrop, hitIndicator, HitsGroup, hhits, hg]
  split_ifs <;> rfl

open private joint_slice joint_sum factor_prime admissible_prime scale_val
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior
open private posterior_le_one sample_probability from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing

private theorem posterior_slice (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (b d : ℕ)
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hd : d ∈ auxiliaryFactors H) :
    ((auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹) •
        CodingPosteriorSpec.scaledLaw P.toPrefixData b d =
      (CodingPosteriorSpec.sampleLaw P.toPrefixData H b).withDensity
        (fun y => CodingPosteriorSpec.posterior P.toPrefixData H b y d) := by
  have hp := CodingPosterior.posterior P H C b hb hdis ⟨d, hd⟩
  ext A hA
  rw [MeasureTheory.withDensity_apply _ hA, ← hp.2.2 A hA d,
    joint_slice _ _ _ _ hA, ite_eq_left hd, Measure.smul_apply, smul_eq_mul]

set_option maxHeartbeats 800000 in
private theorem posterior_integral {B : Type*} [MeasurableSpace B] (ν : Measure B)
    [IsFiniteMeasure ν] (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (b : ℕ)
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hne : (auxiliaryFactors H).Nonempty)
    (f : (Ω × ℕ) × B → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, ‖f x‖ ≤ K) :
    (∫ x, f x ∂(CodingPosteriorSpec.joint P.toPrefixData H b).prod ν) =
      ∫ t, ∑ d ∈ auxiliaryFactors H,
        (CodingPosteriorSpec.posterior P.toPrefixData H b t.1 d).toReal *
          f ((t.1, d), t.2) ∂(CodingPosteriorSpec.sampleLaw P.toPrefixData H b).prod ν := by
  let Q := P.toPrefixData
  let p (d : ℕ) (y : Ω) := CodingPosteriorSpec.posterior Q H b y d
  let μ := CodingPosteriorSpec.sampleLaw Q H b
  let emb (d : ℕ) (y : Ω) := (y, d)
  let F (d : ℕ) (t : Ω × B) := ((t.1, d), t.2)
  letI := sample_probability Q H b hne
  have hp := (CodingPosterior.posterior P H C b hb hdis hne).1
  have hm (d : ℕ) : Measurable (F d) := by
    exact (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hbdd (d : ℕ) (hd : d ∈ auxiliaryFactors H) : ∀ t : Ω × B, ‖(p d t.1).toReal * f (F d t)‖ ≤ K := by
    intro t
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hp1 : (p d t.1).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (posterior_le_one Q H b t.1 d hd)
    exact (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)).trans (by simpa using hK (F d t))
  rw [joint_sum]
  conv_lhs =>
    rw [show (∑ d ∈ auxiliaryFactors H,
      ((auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹) •
        (CodingPosteriorSpec.scaledLaw Q b d).map (emb d)).prod ν =
      ∑ d ∈ auxiliaryFactors H,
        ((μ.prod ν).withDensity (fun t => p d t.1)).map (F d) by
      let M (d : ℕ) := ((auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹) •
        (CodingPosteriorSpec.scaledLaw Q b d).map (emb d)
      change (∑ d ∈ auxiliaryFactors H, M d).prod ν = _
      rw [← Measure.sum_coe_finset _ M, Measure.prod_sum_left,
        Measure.sum_coe_finset _ (fun d => (M d).prod ν)]
      apply Finset.sum_congr rfl
      intro d hd
      have hm' : Measurable (emb d) := measurable_id.prodMk measurable_const
      dsimp only [M]
      rw [← Measure.map_smul _ hm'.aemeasurable, posterior_slice P H C b d hb hdis hd]
      have hmap := Measure.map_prod_map (μ.withDensity (p d)) ν hm'
        (measurable_id : Measurable (id : B → B))
      rw [Measure.map_id, prod_withDensity_left (hp d)] at hmap
      exact hmap]
  have hterm (d : ℕ) (hd : d ∈ auxiliaryFactors H) :
      Integrable (fun t => (p d t.1).toReal * f (F d t)) (μ.prod ν) := by
    have hmeas : Measurable (fun t : Ω × B => (p d t.1).toReal) :=
      (hp d).ennreal_toReal.comp measurable_fst
    exact Integrable.of_bound (hmeas.mul (hf.comp (hm d))).aestronglyMeasurable
      K (Eventually.of_forall (hbdd d hd))
  rw [integral_finsetSum_measure, integral_finsetSum _ hterm]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [integral_map (hm d).aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun t : Ω × B => p d t.1) from (hp d).comp measurable_fst)
        (Eventually.of_forall fun t =>
          (posterior_le_one Q H b t.1 d hd).trans_lt ENNReal.one_lt_top)]
    rfl
  · intro d hd
    letI hfin : IsFiniteMeasure ((μ.prod ν).withDensity (fun t => p d t.1)) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hle : (∫⁻ t : Ω × B, p d t.1 ∂μ.prod ν) ≤
          (∫⁻ _ : Ω × B, (1 : ℝ≥0∞) ∂μ.prod ν) :=
        lintegral_mono (fun t => posterior_le_one Q H b t.1 d hd)
      exact hle.trans_lt (by simp)
    letI : IsFiniteMeasure (((μ.prod ν).withDensity (fun t => p d t.1)).map (F d)) :=
      Measure.isFiniteMeasure_map _ _
    exact Integrable.of_bound hf.aestronglyMeasurable K (Eventually.of_forall hK)

open private mem_groupPrimes_iff from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSelections
open private measurable_from_pieces from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem completed_prod_le {Ω B : Type*} [mΩ : MeasurableSpace Ω] [mB : MeasurableSpace B]
    (μ : Measure Ω) (ν : Measure B) [SFinite μ] [SFinite ν] :
    (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)).prod mB ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω × B) (μ.prod ν))) := by
  unfold MeasurableSpace.prod
  apply sup_le
  · apply MeasurableSpace.comap_le_iff_le_map.mpr
    intro t ht
    change @NullMeasurableSet (Ω × B) (mΩ.prod mB) (Prod.fst ⁻¹' t) (μ.prod ν)
    rw [← Set.prod_univ]
    exact (@NullMeasurableSet.prod Ω B mΩ mB μ ν t Set.univ ht MeasurableSet.univ.nullMeasurableSet)
  · apply MeasurableSpace.comap_le_iff_le_map.mpr
    intro t ht
    exact (@measurable_snd Ω B mΩ mB t ht).nullMeasurableSet

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 700000 in
private theorem measurable_energy {H : ℕ} {C : ℝ} (O : Observable P)
    (hpool : CodingVersionsSpec.PoolReadable H C) (j : ℤ)
    (hit : Ω → Finset (PoolPrime H C))
    (hhit : ∀ p, MeasurableSet {y | p ∈ hit y}) :
    @Measurable (Ω × Marks H C × ℝ) ℝ
      (P.toPrefixData.completedSpace.prod inferInstance) _
      (fun t => ∑ s ∈ scoreLevels P H C t.2.1 t.1 t.2.2,
        riskDrop O H C t.2.1 j t.1 t.2.2 s *
          (if (groupPrimes P H C t.2.1 t.1 t.2.2 s ∩ hit t.1).Nonempty then 1 else 0)) := by
  let X := Ω × Marks H C × ℝ
  let m := P.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace (Marks H C × ℝ))
  let Y := Ω × Marks H C × ℝ × ℝ
  let m' := P.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace (Marks H C × ℝ × ℝ))
  have hsub : (CodingVersionsSpec.initial P H).prod
      (inferInstance : MeasurableSpace (Marks H C × ℝ × ℝ)) ≤ m' :=
    sup_le (le_sup_left.trans' (MeasurableSpace.comap_mono
      (CodingModel.information_le_completed P.toPrefixData H))) le_sup_right
  have hV := CodingVersions.jointMeasurability O H C hpool
  let level (t : X) := orderedScores P H C t.2.1 t.1 t.2.2
  have hm (s : X → ℝ) (hs : Measurable[m] s) :
      Measurable[m, m'] (fun t : X => (t.1, t.2.1, t.2.2, s t)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk hs))
  have hpad : Measurable[m, m'] (fun t : X => (t.1, t.2.1, t.2.2, (0 : ℝ))) :=
    hm (fun _ => 0) measurable_const
  have hlen : Measurable[m] (fun t : X => (level t).length) := by
    have hl : Measurable[m'] (fun t : Y => (orderedScores P H C t.2.1 t.1 t.2.2.1).length) :=
      hV.2.2.2.2.2.1.mono hsub le_rfl
    exact @Measurable.comp X Y ℕ m m' _
      (fun t : Y => (orderedScores P H C t.2.1 t.1 t.2.2.1).length)
      (fun t : X => (t.1, t.2.1, t.2.2, 0)) hl hpad
  have hget (l : ℕ) : Measurable[m] (fun t : X => (level t)[l]?.getD 0) := by
    have hl : Measurable[m'] (fun t : Y =>
      (orderedScores P H C t.2.1 t.1 t.2.2.1)[l]?.getD 0) :=
      (hV.2.2.2.2.2.2 l).mono hsub le_rfl
    exact @Measurable.comp X Y ℝ m m' _
      (fun t : Y => (orderedScores P H C t.2.1 t.1 t.2.2.1)[l]?.getD 0)
      (fun t : X => (t.1, t.2.1, t.2.2, 0)) hl hpad
  have hg (p : PoolPrime H C) : MeasurableSet[m'] {t : Y |
      p ∈ groupPrimes P H C t.2.1 t.1 t.2.2.1 t.2.2.2} := by
    let E (k : ℤ) : Set Y := {t | k ∈ scoreGroup P H C t.2.1 t.1 t.2.2.1 t.2.2.2}
    let B : Set Y := {t | 0 < t.2.1 p}
    let D (k : ℤ) : Set Y := {t | ProfiniteInt.Divides p.val.val (P.z t.1 + (k : ProfiniteInt))}
    rw [show {t : Y | p ∈ groupPrimes P H C t.2.1 t.1 t.2.2.1 t.2.2.2} =
      ⋃ k, E k ∩ ((⋂ a, ⋂ _ : a < k, (E a)ᶜ) ∩ (B ∩ D k)) by
        ext t
        simp [mem_groupPrimes_iff P H, E, B, D]]
    have hsg (k : ℤ) : MeasurableSet[m'] (E k) :=
      measurableSet_setOfPred.mpr ((hV.2.1 k).mono hsub le_rfl)
    have hB : MeasurableSet[m'] B :=
      measurableSet_lt (measurable_const (a := (0 : ℝ)))
        ((measurable_pi_apply p).comp measurable_snd.fst)
    have hD (k : ℤ) : MeasurableSet[m'] (D k) :=
      (((ProfiniteInt.continuous_residue p.val.val).measurable.comp
        ((P.measurable_z.mono (fun _ h => h.nullMeasurableSet) le_rfl).comp
          measurable_fst |>.add_const (k : ProfiniteInt))) (measurableSet_singleton 0))
    exact MeasurableSet.iUnion fun k =>
      (hsg k).inter ((MeasurableSet.iInter fun a =>
        MeasurableSet.iInter fun _ : a < k => (hsg a).compl).inter (hB.inter (hD k)))
  have hhit' : MeasurableSet[m'] {t : Y |
      (groupPrimes P H C t.2.1 t.1 t.2.2.1 t.2.2.2 ∩ hit t.1).Nonempty} := by
    rw [show {t : Y | (groupPrimes P H C t.2.1 t.1 t.2.2.1 t.2.2.2 ∩ hit t.1).Nonempty} =
      ⋃ p : PoolPrime H C, {t : Y | p ∈ groupPrimes P H C t.2.1 t.1 t.2.2.1 t.2.2.2} ∩
        Prod.fst ⁻¹' {y | p ∈ hit y} by ext t; simp [Finset.Nonempty]]
    exact MeasurableSet.iUnion fun p => (hg p).inter
      (measurable_fst ((hhit p).nullMeasurableSet))
  let f (t : Y) :=
    riskDrop O H C t.2.1 j t.1 t.2.2.1 t.2.2.2 *
      (if (groupPrimes P H C t.2.1 t.1 t.2.2.1 t.2.2.2 ∩ hit t.1).Nonempty then 1 else 0)
  have hf : Measurable[m'] f := ((hV.2.2.2.2.1 j).mono hsub le_rfl).mul
    (Measurable.ite hhit' measurable_const measurable_const)
  let g (l : ℕ) (t : X) := f (t.1, t.2.1, t.2.2, (level t)[l]?.getD 0)
  letI : MeasurableSpace X := m
  have hm' : Measurable (fun t : X => ∑ l ∈ Finset.range (level t).length, g l t) :=
    measurable_from_pieces _ (fun n t => ∑ l ∈ Finset.range n, g l t)
      (fun n => (fun t : X => (level t).length) ⁻¹' {n})
      (fun n => Finset.measurable_sum _ fun l _ => hf.comp (hm _ (hget l)))
      (fun n => hlen (measurableSet_singleton n)) (fun t => ⟨_, rfl⟩)
      (fun n t ht => by rw [show (level t).length = n from ht])
  convert hm' using 1
  funext t
  symm
  let L := level t
  have hn : L.Nodup := Finset.sort_nodup _ _
  have hfs : L.toFinset = scoreLevels P H C t.2.1 t.1 t.2.2 := by simp [L, level, orderedScores]
  rw [← hfs]
  apply Finset.sum_bij (fun l _ => L[l]?.getD 0)
  · intro l hl
    have h := Finset.mem_range.mp hl
    change L[l]?.getD 0 ∈ L.toFinset
    rw [List.getElem?_eq_getElem h, Option.getD_some, List.mem_toFinset]
    exact List.getElem_mem h
  · intro l hl k hk he
    have h₁ := Finset.mem_range.mp hl
    have h₂ := Finset.mem_range.mp hk
    change L[l]?.getD 0 = L[k]?.getD 0 at he
    rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at he
    have h : L[l] = L[k] := he
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hn) (by exact h))
  · intro s hs
    obtain ⟨l, hl, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hs)
    exact ⟨l, Finset.mem_range.mpr hl, by simp [List.getElem?_eq_getElem hl, he]⟩
  · intro l hl
    rfl

private theorem integral_diff_le_wrap {B K : Type v} [MeasurableSpace B] [MeasurableSpace K]
    (P : PrefixModel Ω) (ν : Measure B) (κ : Measure K)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (H n i : ℕ) (hH : 0 < H) (hi : i < n)
    (W : Ω × B → K → ℝ)
    (hm : Measurable (fun t : (Ω × B) × K => W t.1 t.2))
    (M : ℝ) (hM : 0 ≤ M)
    (hW : ∀ X w, 0 ≤ W X w)
    (hmean : ∀ᵐ X ∂(P.M CodingRecenterSpec.unitCutoff).prod ν,
      (∫⁻ w, ENNReal.ofReal (W X w) ∂κ) = 1)
    (A A' : (Ω × B) × K × ℝ → ℝ)
    (hA : Integrable (fun t => W t.1 t.2.1 * A t)
      (((P.M CodingRecenterSpec.unitCutoff).prod ν).prod (κ.prod offsetLaw)))
    (hA' : Integrable (fun t => W t.1 t.2.1 * A' t)
      (((P.M CodingRecenterSpec.unitCutoff).prod ν).prod (κ.prod offsetLaw)))
    (ha : ∀ᵐ t ∂((P.M CodingRecenterSpec.unitCutoff).prod ν).prod (κ.prod offsetLaw),
      A t ∈ Icc 0 M ∧ A' t ∈ Icc 0 M ∧
        (¬ CodingRecenterSpec.wrap P H i t.1.1 t.2.2 → A t = A' t)) :
    |(∫ t, W t.1 t.2.1 * A t ∂((P.M CodingRecenterSpec.unitCutoff).prod ν).prod
        (κ.prod offsetLaw)) -
      (∫ t, W t.1 t.2.1 * A' t ∂((P.M CodingRecenterSpec.unitCutoff).prod ν).prod
        (κ.prod offsetLaw))| ≤ M * (CodingRecenterSpec.wrapBound H n).toReal := by
  letI := P.probability CodingRecenterSpec.unitCutoff
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  let μ := ((P.M CodingRecenterSpec.unitCutoff).prod ν).prod (κ.prod offsetLaw)
  let E : Set ((Ω × B) × K × ℝ) := {t | CodingRecenterSpec.wrap P H i t.1.1 t.2.2}
  let f (t : (Ω × B) × K × ℝ) := W t.1 t.2.1 * A t - W t.1 t.2.1 * A' t
  let g := E.indicator (fun t => ENNReal.ofReal (W t.1 t.2.1))
  have hWg := CodingRecenter.weightedWrapProbability P ν κ H n i
    (fun X w => ENNReal.ofReal (W X w)) hH hi hm.ennreal_ofReal hmean
  have hfin : CodingRecenterSpec.wrapBound H n < ∞ := by
    apply lt_of_le_of_lt (b := ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞)) _ (by simp)
    exact lintegral_mono fun _ => by simpa using ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have he : MeasurableSet E := measurableSet_le measurable_const
    (measurable_snd.snd.add ((measurable_const.div (measurable_const.mul
      (P.measurable_u.comp measurable_fst.fst)))))
  have hg : Measurable g := (hm.comp (measurable_fst.prodMk measurable_snd.fst)).ennreal_ofReal.indicator he
  have hnorm : ∀ᵐ t ∂μ, ENNReal.ofReal ‖f t‖ ≤ ENNReal.ofReal M * g t := by
    filter_upwards [ha] with t ht
    by_cases htE : t ∈ E
    · have hd : |A t - A' t| ≤ M := abs_le.mpr ⟨by linarith [ht.1.1, ht.2.1.2],
        by linarith [ht.1.2, ht.2.1.1]⟩
      simp only [g, Set.indicator_of_mem htE]
      rw [← ENNReal.ofReal_mul hM]
      apply ENNReal.ofReal_le_ofReal
      change ‖W t.1 t.2.1 * A t - W t.1 t.2.1 * A' t‖ ≤ _
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW _ _), mul_comm M]
      exact mul_le_mul_of_nonneg_left hd (hW _ _)
    · simp [f, ht.2.2 htE, g, htE]
  have hI : (∫⁻ t, ENNReal.ofReal ‖f t‖ ∂μ) ≤
      ENNReal.ofReal M * CodingRecenterSpec.wrapBound H n := by
    refine (lintegral_mono_ae hnorm).trans ?_
    rw [lintegral_const_mul _ hg]
    exact mul_le_mul_right hWg _
  rw [← integral_sub hA hA']
  change |∫ t, f t ∂μ| ≤ _
  have htop : ENNReal.ofReal M * CodingRecenterSpec.wrapBound H n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have h := ENNReal.toReal_mono htop hI
  have hfi : Integrable f μ := hA.sub hA'
  simp only [ofReal_norm] at h
  rw [← ofReal_integral_norm_eq_lintegral_enorm hfi, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hM] at h
  exact (norm_integral_le_integral_norm f).trans h

open private average_bounds hit_bounded origin_bounded hit_measurableSet marks_probability
  mass_bounded from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing
open private joint_probability from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDispersion

private theorem row_bounds {H : ℕ} {C D : ℝ} (b d : ℕ) (F : Finset ℤ)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (z : ProfiniteInt) (w : Marks H C) :
    rowWeight H C D b d z F w ∈ Icc 0 ((markProbability H D)⁻¹ ^ F.card) := by
  unfold rowWeight
  constructor
  · exact Finset.prod_nonneg fun h _ => (average_bounds hθ hθ₁ w _).1
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun h _ => (average_bounds hθ hθ₁ w _).1)
      (fun h _ => (average_bounds hθ hθ₁ w _).2)

private theorem row_measurable {H : ℕ} {C D : ℝ} (b d : ℕ) (F : Finset ℤ)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1) :
    Measurable (fun t : ProfiniteInt × Marks H C => rowWeight H C D b d t.1 F t.2) :=
  Finset.measurable_prod _ fun h _ => by
    obtain ⟨hm, _⟩ := hit_bounded (C := C) b d h hθ hθ₁
    exact hm

private theorem row_measurable_comp {X : Type*} [MeasurableSpace X] {H : ℕ} {C D : ℝ}
    (b : ℕ) (F : Finset ℤ) (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    {z : X → ProfiniteInt} {w : X → Marks H C} {d : X → ℕ}
    (hz : Measurable z) (hw : Measurable w) (hd : Measurable d) :
    Measurable (fun t => rowWeight H C D b (d t) (z t) F (w t)) := by
  let f (t : (ProfiniteInt × Marks H C) × ℕ) := rowWeight H C D b t.2 t.1.1 F t.1.2
  have hf : Measurable f := measurable_from_prod_countable_left
    (fun d : ℕ => row_measurable (C := C) b d F hθ hθ₁)
  exact @Measurable.comp X ((ProfiniteInt × Marks H C) × ℕ) ℝ _ _ _
    f (fun t => ((z t, w t), d t)) hf ((hz.prodMk hw).prodMk hd)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
private theorem averaging_offOrigin (P : PrefixModel Ω) {H : ℕ} {C D : ℝ}
    {b : ℕ} (hb : AdmissibleMultiplier H C b)
    (hsep : Disjoint (pool H C) (auxiliaryPrimes H))
    (hne : (auxiliaryFactors H).Nonempty)
    (F : Finset ℤ) (hF : 0 ∈ F)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (g : Ω × Marks H C × ℝ → ℝ) (hg : Measurable g) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ t, g t ∈ Icc 0 M) :
    let Q := P.toPrefixData
    let μ := CodingPosteriorSpec.sampleLaw Q H b
    let ν := (marksLaw H C D).prod offsetLaw
    let W (t : Ω × Marks H C × ℝ) := originWeight H C D b (P.z t.1) t.2.1
    |(∫ t : (Ω × ℕ) × Marks H C × ℝ,
        rowWeight H C D b t.1.2 (P.z t.1.1) F t.2.1 * g (t.1.1, t.2)
        ∂(CodingPosteriorSpec.joint Q H b).prod ν) -
      (∫ t, W t * g t ∂μ.prod ν)| ≤
      M * ∫ t, originWeight H C D b (P.z t.1) t.2 *
        |CodingMixingSpec.mass Q H C D b F (fun _ _ => 1) t - 1|
        ∂CodingMixingSpec.law Q H C D b := by
  dsimp only
  let Q := P.toPrefixData
  let μ := CodingPosteriorSpec.sampleLaw Q H b
  let ν := (marksLaw H C D).prod offsetLaw
  let W (t : Ω × Marks H C × ℝ) := originWeight H C D b (P.z t.1) t.2.1
  let m (t : Ω × Marks H C) := CodingMixingSpec.mass Q H C D b F (fun _ _ => 1) t
  let T (t : Ω × Marks H C × ℝ) := (t.1, t.2.1)
  let R (t : (Ω × ℕ) × Marks H C × ℝ) :=
    rowWeight H C D b t.1.2 (P.z t.1.1) F t.2.1 * g (t.1.1, t.2)
  letI := sample_probability Q H b hne
  letI := marks_probability (C := C) hθ hθ₁
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  let X := (Ω × ℕ) × Marks H C × ℝ
  have hRrow : Measurable (fun t : X =>
      rowWeight H C D b t.1.2 (P.z t.1.1) F t.2.1) :=
    row_measurable_comp b F hθ hθ₁ (z := fun t : X => P.z t.1.1) (w := fun t => t.2.1)
      (d := fun t => t.1.2) (P.measurable_z.comp measurable_fst.fst)
      measurable_snd.fst measurable_fst.snd
  have hr : Measurable R := hRrow.mul (hg.comp (measurable_fst.fst.prodMk measurable_snd))
  have hR (t) : ‖R t‖ ≤ (markProbability H D)⁻¹ ^ F.card * M := by
    dsimp only [R]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (row_bounds b t.1.2 F hθ hθ₁ _ _).1,
      abs_of_nonneg (hbound (t.1.1, t.2)).1]
    exact mul_le_mul (row_bounds b t.1.2 F hθ hθ₁ _ _).2
      (hbound _).2 (hbound _).1 (by positivity)
  have hpost := posterior_integral ν P H C b hb hsep hne R hr _ hR
  change |(∫ t, R t ∂(CodingPosteriorSpec.joint Q H b).prod ν) -
    (∫ t, W t * g t ∂μ.prod ν)| ≤ _
  rw [hpost]
  have hf (t : Ω × Marks H C × ℝ) :
      (∑ d ∈ auxiliaryFactors H, (CodingPosteriorSpec.posterior Q H b t.1 d).toReal *
        R ((t.1, d), t.2)) = W t * g t * m (T t) := by
    simp only [m, CodingMixingSpec.mass, T, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    dsimp only [R, W]
    rw [CodingHits.rowWeightSplit H C D b d (P.z t.1) F t.2.1 hF]
    ring
  rw [show (∫ t, ∑ d ∈ auxiliaryFactors H,
      (CodingPosteriorSpec.posterior Q H b t.1 d).toReal * R ((t.1, d), t.2) ∂μ.prod ν) =
      ∫ t, W t * g t * m (T t) ∂μ.prod ν from
        integral_congr_ae (Eventually.of_forall hf)]
  obtain ⟨hom, _⟩ := origin_bounded (H := H) (C := C) (D := D) b hθ hθ₁
  have hw : Measurable W :=
    @Measurable.comp (Ω × Marks H C × ℝ) (ProfiniteInt × Marks H C) ℝ _ _ _
      (fun t => originWeight H C D b t.1 t.2) (fun t => (P.z t.1, t.2.1))
      hom ((P.measurable_z.comp measurable_fst).prodMk measurable_snd.fst)
  have hw₀ (t) : 0 ≤ W t := (average_bounds hθ hθ₁ t.2.1 _).1
  have hmb := mass_bounded (Q := Q) (H := H) (C := C) (D := D) (b := b) (F := F) hθ hθ₁
    (CodingPosterior.posterior P H C b hb hsep hne).1
    (test := fun _ _ => 1) (fun _ => CodingMixing.Bounded.const 1)
  let f (t : Ω × Marks H C) := originWeight H C D b (P.z t.1) t.2 * |m t - 1|
  obtain ⟨hmm, Km, hKm⟩ := hmb
  have hTm : Measurable T := measurable_fst.prodMk measurable_snd.fst
  have hme : Measurable (fun t => m (T t)) :=
    @Measurable.comp (Ω × Marks H C × ℝ) (Ω × Marks H C) ℝ _ _ _ m T hmm hTm
  have hwi (t) : ‖W t * g t‖ ≤ (markProbability H D)⁻¹ * M := by
    rw [norm_mul, Real.norm_of_nonneg (hw₀ t), Real.norm_of_nonneg (hbound t).1]
    exact mul_le_mul (average_bounds hθ hθ₁ t.2.1 _).2 (hbound t).2
      (hbound t).1 (by positivity)
  have hi : Integrable (fun t => W t * g t) (μ.prod ν) :=
    Integrable.of_bound (hw.mul hg).aestronglyMeasurable _ (Eventually.of_forall hwi)
  have hi' : Integrable (fun t => W t * g t * m (T t)) (μ.prod ν) :=
    Integrable.of_bound ((hw.mul hg).mul hme).aestronglyMeasurable _
      (Eventually.of_forall fun t => by
        rw [norm_mul]
        exact mul_le_mul (hwi t) (hKm (T t)) (norm_nonneg _)
          (mul_nonneg (by positivity) hM))
  have ht : MeasurePreserving T (μ.prod ν) (CodingMixingSpec.law Q H C D b) := by
    change MeasurePreserving (Prod.map id Prod.fst) (μ.prod ν)
      (μ.prod (marksLaw H C D))
    exact (MeasurePreserving.id μ).prod measurePreserving_fst
  have hfm : Measurable f := (hom.comp
    ((P.measurable_z.comp measurable_fst).prodMk measurable_snd)).mul
      (hmm.sub_const 1).abs
  have hfi : Integrable f (CodingMixingSpec.law Q H C D b) := by
    change Integrable f (μ.prod (marksLaw H C D))
    apply Integrable.of_bound hfm.aestronglyMeasurable ((markProbability H D)⁻¹ * (Km + 1))
    exact Eventually.of_forall fun t => by
      change ‖markAverage D t.2 (originPrimes H C b (P.z t.1)) * |m t - 1|‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (average_bounds hθ hθ₁ t.2 _).1,
        Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul (average_bounds hθ hθ₁ t.2 _).2
        ((abs_sub_le (m t) 0 1).trans
          (by simpa [Real.norm_eq_abs] using add_le_add_right (hKm t) 1))
        (abs_nonneg _) (by positivity)
  rw [← integral_sub hi' hi]
  change ‖∫ t, W t * g t * m (T t) - W t * g t ∂μ.prod ν‖ ≤ _
  apply le_trans (norm_integral_le_integral_norm _)
  rw [← MeasureTheory.integral_const_mul M f, ← ht.map_eq,
    integral_map ht.measurable.aemeasurable (hfm.const_mul M).aestronglyMeasurable]
  apply integral_mono_ae (hi'.sub hi).norm (((ht.integrable_comp hfm.aestronglyMeasurable).mpr hfi).const_mul M)
  exact Eventually.of_forall fun t => by
    change ‖W t * g t * m (T t) - W t * g t‖ ≤ M * f (T t)
    rw [show W t * g t * m (T t) - W t * g t = W t * g t * (m (T t) - 1) by ring,
      norm_mul, Real.norm_of_nonneg (mul_nonneg (hw₀ t) (hbound t).1), Real.norm_eq_abs]
    change W t * g t * |m (T t) - 1| ≤ M * (W t * |m (T t) - 1|)
    calc
      _ ≤ W t * M * |m (T t) - 1| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound t).2 (hw₀ t))
          (abs_nonneg _)
      _ = _ := by ring

open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws
open private prod_right_finset measurable_sample from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior
open private markProbability_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap

private theorem stable_seed (s : SeedEnergyData)
    {H : ℕ} {C : ℝ} {b d : ℕ+} (hb : AdmissibleMultiplier H C b.val)
    (hd : d.val ∈ auxiliaryFactors H)
    (hsep : Disjoint (pool H C ∪ auxiliaryPrimes H) s.primes) (x : Ω) :
    s.rho (P.z (upperSample P b d x)) = s.rho (P.z x) := by
  have hpr : ∀ p ∈ s.primes, ¬p.val ∣ (b * d : ℕ+).val := by
    intro p hp hdiv
    apply Finset.disjoint_left.mp hsep _ hp
    change p.val ∣ b.val * d.val at hdiv
    exact (p.property.dvd_mul.mp hdiv).elim
      (fun h => Finset.mem_union_left _ (admissible_prime hb p h))
      (fun h => Finset.mem_union_right _ (factor_prime hd p h))
  rw [upperSample, P.dilate_z]
  exact (CodingBounds.dilation s.π₀ s.wIn s.divisor_primes (b * d) hpr).1 (P.z x)

private theorem ae_auxiliary (H : ℕ) : ∀ᵐ d ∂auxiliaryLaw H, d ∈ auxiliaryFactors H := by
  unfold auxiliaryLaw
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro d hd
  exact Measure.ae_smul_measure (by simpa using hd) _

private theorem aux_scale {H d : ℕ} (hd : d ∈ auxiliaryFactors H) :
    (CodingPosteriorSpec.positiveScale d).val = d :=
  scale_val (auxiliaryFactor_pos hd)

private theorem joint_scale {H d : ℕ} (hd : d ∈ auxiliaryFactors H) (b : ℕ+) :
    CodingPosteriorSpec.positiveScale (b.val * d) = b * CodingPosteriorSpec.positiveScale d :=
  Subtype.ext (by
    change (CodingPosteriorSpec.positiveScale (b.val * d)).val =
      b.val * (CodingPosteriorSpec.positiveScale d).val
    exact (scale_val (Nat.mul_pos b.property (auxiliaryFactor_pos hd))).trans
      (congrArg (b.val * ·) (aux_scale hd).symm))

private theorem ae_draws_of_sections {B : Type*} [MeasurableSpace B]
    (μ : Measure Ω) [SFinite μ] (ν : Measure B) [SFinite ν] (H : ℕ)
    {p : (Ω × ℕ) × B → Prop}
    (h : ∀ d ∈ auxiliaryFactors H, ∀ᵐ t ∂μ.prod ν, p ((t.1, d), t.2)) :
    ∀ᵐ t ∂(μ.prod (auxiliaryLaw H)).prod ν, p t := by
  have hdec : (μ.prod (auxiliaryLaw H)).prod ν = ∑ d ∈ auxiliaryFactors H,
      ((auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹) •
        (μ.prod ν).map (fun t : Ω × B => ((t.1, d), t.2)) := by
    unfold auxiliaryLaw
    rw [Measure.prod_smul_right, prod_right_finset, Measure.prod_smul_left]
    let M (d : ℕ) := (d : ℝ≥0∞)⁻¹ • μ.prod (Measure.dirac d)
    rw [show (∑ d ∈ auxiliaryFactors H, μ.prod ((d : ℝ≥0∞)⁻¹ • Measure.dirac d)) =
      ∑ d ∈ auxiliaryFactors H, M d by simp [M, Measure.prod_smul_right]]
    rw [← Measure.sum_coe_finset _ M, Measure.prod_sum_left,
      Measure.sum_coe_finset _ (fun d => (M d).prod ν), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [M]
    rw [Measure.prod_smul_left, smul_smul, Measure.prod_dirac]
    have hmap := Measure.map_prod_map μ ν
      (measurable_id.prodMk (measurable_const (a := d))) (measurable_id : Measurable (id : B → B))
    rw [Measure.map_id] at hmap
    exact congrArg (((auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹) • ·) hmap
  rw [hdec, ae_finsetSum_measure_iff]
  intro d hd
  exact Measure.ae_smul_measure (by
    let emb : Ω × B → (Ω × ℕ) × B := fun t => ((t.1, d), t.2)
    have he : MeasurableEmbedding emb := by
      exact ((measurableEmbedding_prod_mk_right d).prodMap MeasurableEmbedding.id)
    exact he.ae_map_iff.mpr (h d hd)) _

private theorem aemeasurable_energy {H : ℕ} {C : ℝ} (O : Observable P)
    (hpool : CodingVersionsSpec.PoolReadable H C) (j : ℤ)
    (hit : Ω → Finset (PoolPrime H C))
    (hhit : ∀ p, MeasurableSet {y | p ∈ hit y})
    (ν : Measure (Marks H C × ℝ)) [SFinite ν] :
    AEMeasurable (fun t : Ω × Marks H C × ℝ =>
      ∑ s ∈ scoreLevels P H C t.2.1 t.1 t.2.2,
        riskDrop O H C t.2.1 j t.1 t.2.2 s *
          (if (groupPrimes P H C t.2.1 t.1 t.2.2 s ∩ hit t.1).Nonempty then 1 else 0))
      (P.toPrefixData.reference.prod ν) := by
  letI := CodingModel.reference_probability P.toPrefixData
  exact NullMeasurable.aemeasurable
    ((measurable_energy O hpool j hit hhit).mono (completed_prod_le _ ν) le_rfl)

private theorem dilation_quasi (P : PrefixModel Ω) (a : ℕ+) :
    QuasiMeasurePreserving (P.D a) (P.M CodingRecenterSpec.unitCutoff)
      P.toPrefixData.reference :=
  ⟨P.measurable_D a, ((CodingModel.prefix_absolutelyContinuous P.toPrefixData
      CodingRecenterSpec.unitCutoff).map (P.measurable_D a)).trans
    (CodingObservable.dilation_nonsingular P a).absolutelyContinuous⟩

private theorem centeredOffsets_eventually {n : ℕ} (C D : ℝ) (hD : 1 < D) (hC : D + 20 < C)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ i : Fin n,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b →
        let Q := P.toPrefixData
        (∫ t, originWeight H C D b (Q.z t.1) t.2 *
          |CodingMixingSpec.mass Q H C D b (centeredOffsets n i.val) (fun _ _ => 1) t - 1|
          ∂CodingMixingSpec.law Q H C D b) ≤ ε := by
  apply Filter.eventually_all.mpr
  exact fun i => CodingMixing.weightMixing (centeredOffsets n i.val)
    (zero_mem_centeredOffsets i) C D hD hC ε hε

private theorem targetEnergy_bounds (O : Observable P) (H : ℕ) (C : ℝ)
    (w : Marks H C) (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ : ℝ)
    (h₀ : ∀ j s, 0 ≤ riskDrop O H C w j y ξ s)
    (h₁ : ∀ j, (∑ s ∈ scoreLevels P H C w y ξ, riskDrop O H C w j y ξ s) ≤ 1) :
    targetEnergy O H C w b d i y ξ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun s _ => ?_), le_trans (Finset.sum_le_sum (fun s _ => ?_)) (h₁ ((i.val : ℤ) * b.val * d.val))⟩
  · unfold targetDrop hitIndicator
    split <;> simp [h₀]
  · unfold targetDrop hitIndicator
    split <;> simp [h₀]

private theorem weighted_energy_interval (s : SeedEnergyData)
    (z : ProfiniteInt) {A : ℝ} (hA : A ∈ Icc (0 : ℝ) 1) :
    s.rho z * A ∈ Icc (0 : ℝ) s.M₀ := by
  have h := s.weight_bounds z
  refine ⟨mul_nonneg h.1 hA.1, ?_⟩
  simpa only [mul_one, SeedEnergyData.rho] using
    (mul_le_mul h.2 hA.2 hA.1 (zero_le_one.trans s.M₀_ge_one))

private theorem bounded_origin_kernel (O : Observable P) (s : SeedEnergyData)
    (H : ℕ) (C D : ℝ) (b : ℕ+) (hpool : CodingVersionsSpec.PoolReadable H C)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1) :
    ∃ g : Ω × Marks H C × ℝ → ℝ, Measurable g ∧ (∀ t, g t ∈ Icc 0 s.M₀) ∧
      g =ᵐ[P.toPrefixData.reference.prod ((marksLaw H C D).prod offsetLaw)]
        fun t => s.rho (P.z t.1) * originEnergy O H C t.2.1 b t.1 t.2.2 := by
  let ρ := P.toPrefixData.reference
  let ν := (marksLaw H C D).prod offsetLaw
  letI := marks_probability (C := C) hθ hθ₁
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  have hm : AEMeasurable (fun t : Ω × Marks H C × ℝ =>
      originEnergy O H C t.2.1 b t.1 t.2.2) (ρ.prod ν) := by
    have hhit : ∀ p, MeasurableSet {y : Ω | p ∈ originPrimes H C b.val (P.z y)} := fun p => by
      simp_rw [← CodingHits.hitPrimesZero H C b.val 1]
      exact P.measurable_z (hit_measurableSet b.val 1 0 p)
    exact aemeasurable_energy O hpool 0 _ hhit ν
  let f (t : Ω × Marks H C × ℝ) := s.rho (P.z t.1) * originEnergy O H C t.2.1 b t.1 t.2.2
  have hf : AEMeasurable f (ρ.prod ν) :=
    ((CodingWeight.measurable_weight s.π₀ s.wIn).comp
      (P.measurable_z.comp measurable_fst)).aemeasurable.mul hm
  let g (t : Ω × Marks H C × ℝ) := min s.M₀ (max 0 (hf.mk f t))
  have h₀ : 0 ≤ s.M₀ := zero_le_one.trans s.M₀_ge_one
  refine ⟨g, measurable_const.min (measurable_const.max hf.measurable_mk),
    fun t => ⟨le_min h₀ (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  filter_upwards [hf.ae_eq_mk, Measure.quasiMeasurePreserving_fst.ae (CodingVersions.groupDrops O H)]
    with t ht hdrop
  obtain ⟨hn, hs, _⟩ := hdrop C t.2.1 t.2.2
  have hA := originEnergy_bounds O H C t.2.1 b t.1 t.2.2 (hn 0) (hs 0)
  have h := weighted_energy_interval s (P.z t.1) hA
  change min s.M₀ (max 0 (hf.mk f t)) = f t
  rw [← ht, max_eq_right h.1, min_eq_right h.2]

open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
private theorem centered_estimate (O : Observable P) (s : SeedEnergyData)
    (H : ℕ) (C D : ℝ) (b : ℕ+) (i : Fin s.n)
    (hb : AdmissibleMultiplier H C b.val) (hH : 0 < H)
    (hsep : Disjoint (pool H C) (auxiliaryPrimes H))
    (hsep' : Disjoint (pool H C ∪ auxiliaryPrimes H) s.primes)
    (hpool : CodingVersionsSpec.PoolReadable H C) (hne : (auxiliaryFactors H).Nonempty)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (hnorm : ∀ d ∈ auxiliaryFactors H, ∀ z : ProfiniteInt,
        (∫ w, rowWeight H C D b.val d z (offsets s.n) w ∂marksLaw H C D) = 1) :
    |targetMean O s H C D b i - originMean O s H C D b| ≤
      s.M₀ * (CodingRecenterSpec.wrapBound H s.n).toReal +
      s.M₀ * ∫ t, originWeight H C D b.val (P.z t.1) t.2 *
        |CodingMixingSpec.mass P.toPrefixData H C D b.val (centeredOffsets s.n i.val)
          (fun _ _ => 1) t - 1| ∂CodingMixingSpec.law P.toPrefixData H C D b.val := by
  let Q := P.toPrefixData
  let μ := P.M CodingRecenterSpec.unitCutoff
  let κ : Measure (Marks H C) := marksLaw H C D
  let ν := κ.prod offsetLaw
  let X := (Ω × ℕ) × Marks H C × ℝ
  let σ : Measure X := (μ.prod (auxiliaryLaw H)).prod ν
  let d (j : ℕ) : ℕ+ := CodingPosteriorSpec.positiveScale j
  let y (x : Ω × ℕ) : Ω := upperSample P b (d x.2) x.1
  let F : Finset ℤ := centeredOffsets s.n i.val
  letI := P.probability CodingRecenterSpec.unitCutoff
  letI := CodingDraws.auxiliaryLawProbability H hne
  letI := marks_probability (C := C) hθ hθ₁
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  letI := CodingModel.reference_probability Q
  have hM : 0 ≤ s.M₀ := zero_le_one.trans s.M₀_ge_one
  obtain ⟨g, hg, hgI, hgAE⟩ := bounded_origin_kernel O s H C D b hpool hθ hθ₁
  let U (t : X) : Ω × Marks H C × ℝ := (y t.1, t.2)
  let W (x : Ω × ℕ) (w : Marks H C) : ℝ :=
    selectionWeight P H C D w b (d x.2) s.n (y x)
  let A (t : X) : ℝ := s.rho (P.z t.1.1 + (i.val : ProfiniteInt)) *
    targetEnergy O H C t.2.1 b (d t.1.2) i (y t.1) t.2.2
  let T (t : X) : X := ((shift P (i.val : ℤ) t.1.1, t.1.2), t.2.1,
    Int.fract (t.2.2 + CodingRecenterSpec.offsetIncrement P H i.val t.1.1))
  let G (t : X) : ℝ := rowWeight H C D b.val (d t.1.2).val (P.z (y t.1)) F t.2.1 * g (U t)
  let W₀ (t : Ω × Marks H C × ℝ) : ℝ := originWeight H C D b.val (P.z t.1) t.2.1
  have hy : Measurable y :=
    measurable_from_prod_countable_left fun j => P.measurable_D (b * d j)
  have hrow (S : Finset ℤ) : Measurable (fun t : (Ω × ℕ) × Marks H C =>
      rowWeight H C D b.val (d t.1.2).val (P.z (y t.1)) S t.2) :=
    row_measurable_comp b.val S hθ hθ₁
      (z := fun t : (Ω × ℕ) × Marks H C => P.z (y t.1)) (w := Prod.snd)
      (d := fun t => (d t.1.2).val)
      (P.measurable_z.comp (hy.comp measurable_fst)) measurable_snd
      ((measurable_of_countable (fun j : ℕ => (d j).val)).comp measurable_fst.snd)
  have hW : Measurable (fun t : (Ω × ℕ) × Marks H C => W t.1 t.2) := hrow _
  have hWR (x : Ω × ℕ) (w : Marks H C) : W x w ∈
      Icc 0 ((markProbability H D)⁻¹ ^ (offsets s.n).card) :=
    row_bounds b.val (d x.2).val (offsets s.n) hθ hθ₁ (P.z (y x)) w
  have hG : Measurable G :=
    ((hrow F).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hg.comp ((hy.comp measurable_fst).prodMk measurable_snd))
  have hmean : ∀ᵐ x ∂μ.prod (auxiliaryLaw H), (∫⁻ w, ENNReal.ofReal (W x w) ∂κ) = 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_auxiliary H)] with x hx
    have he : (∫ w, W x w ∂κ) = 1 := by
      change (∫ w, rowWeight H C D b.val (CodingPosteriorSpec.positiveScale x.2).val
        (P.z (y x)) (offsets s.n) w ∂κ) = 1
      rw [aux_scale hx]
      exact hnorm x.2 hx (P.z (y x))
    have hi' : Integrable (W x) κ :=
      Integrable.of_bound (hW.comp measurable_prodMk_left).aestronglyMeasurable _
        (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hWR x w).1]; exact (hWR x w).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun w => (hWR x w).1), he,
      ENNReal.ofReal_one]
  have hT : MeasurePreserving T σ σ := by
    let q : X ≃ᵐ Ω × (ℕ × Marks H C) × ℝ :=
      MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.refl Ω).prodCongr MeasurableEquiv.prodAssoc.symm)
    have hq : MeasurePreserving q σ (μ.prod (((auxiliaryLaw H).prod κ).prod offsetLaw)) :=
      ((MeasurePreserving.id μ).prod (MeasurePreserving.symm MeasurableEquiv.prodAssoc
        (measurePreserving_prodAssoc (auxiliaryLaw H) κ offsetLaw))).comp
        (measurePreserving_prodAssoc μ (auxiliaryLaw H) ν)
    exact (MeasurePreserving.symm q hq).comp ((CodingRecenter.jointLaw P ((auxiliaryLaw H).prod κ) H i.val).comp hq)
  have hUAE : g ∘ U =ᵐ[σ] (fun t => s.rho (P.z (U t).1) *
      originEnergy O H C t.2.1 b (U t).1 t.2.2) := by
    apply ae_draws_of_sections μ ν H
    intro j hj
    exact ((dilation_quasi P (b * d j)).prodMap
      (MeasurePreserving.id ν).quasiMeasurePreserving).ae hgAE
  have hrisk : ∀ᵐ t ∂σ, A t ∈ Icc 0 s.M₀ ∧
      (¬ CodingRecenterSpec.wrap P H i.val t.1.1 t.2.2 →
        targetEnergy O H C t.2.1 b (d t.1.2) i (y t.1) t.2.2 =
          originEnergy O H C t.2.1 b (U (T t)).1 (T t).2.2) := by
    apply ae_draws_of_sections μ ν H
    intro j hj
    have hh := (dilation_quasi P (b * d j)).ae (CodingVersions.groupDrops O H)
    have ht := recenteredEnergy O H C b (d j) i hH
    have hξ : ∀ᵐ t : Marks H C × ℝ ∂ν, t.2 ∈ Ico (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae CodingRisk.offsetLaw_ae_mem
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
      Measure.quasiMeasurePreserving_fst.ae ht, Measure.quasiMeasurePreserving_snd.ae hξ] with t h₀ h₁ h₂
    obtain ⟨hₐ, hᵦ, _⟩ := h₀ C t.2.1 t.2.2
    exact ⟨weighted_energy_interval s _ (targetEnergy_bounds O H C t.2.1 b (d j) i _ _ hₐ hᵦ),
      fun h => h₁ t.2.1 t.2.2 h₂ h⟩
  have hAmeas : AEMeasurable A σ := by
    have hmeas (j : ℕ) : AEMeasurable (fun t : Ω × Marks H C × ℝ => A ((t.1, j), t.2)) (μ.prod ν) := by
      have hh : AEMeasurable (fun t : Ω × Marks H C × ℝ =>
          targetEnergy O H C t.2.1 b (d j) i t.1 t.2.2) (Q.reference.prod ν) := by
        have hhits : ∀ p, MeasurableSet {y : Ω |
          p ∈ hitPrimes H C b.val (d j).val (P.z y) (i.val : ℤ)} :=
          fun p => P.measurable_z (hit_measurableSet b.val (d j).val _ p)
        convert aemeasurable_energy O hpool
          ((i.val : ℤ) * (b.val : ℤ) * ((d j).val : ℤ)) _ hhits ν using 1
        funext t
        unfold targetEnergy targetDrop hitIndicator HitsGroup
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> rfl
      let E (t : Ω × Marks H C × ℝ) := targetEnergy O H C t.2.1 b (d j) i t.1 t.2.2
      let L (t : Ω × Marks H C × ℝ) := (P.D (b * d j) t.1, t.2)
      let ρi (t : Ω × Marks H C × ℝ) := s.rho (P.z t.1 + (i.val : ProfiniteInt))
      have hL : QuasiMeasurePreserving L (μ.prod ν) (Q.reference.prod ν) :=
        (dilation_quasi P (b * d j)).prodMap (MeasurePreserving.id ν).quasiMeasurePreserving
      have hE : AEMeasurable (E ∘ L) (μ.prod ν) :=
        @AEMeasurable.comp_quasiMeasurePreserving _ _ _ _ _ _ _ _ L E hh hL
      have hρ : Measurable ρi := (CodingWeight.measurable_weight s.π₀ s.wIn).comp
        ((P.measurable_z.comp measurable_fst).add_const (i.val : ProfiniteInt))
      change AEMeasurable (fun t => ρi t * E (L t)) (μ.prod ν)
      exact hρ.aemeasurable.mul hE
    let Y := (Ω × Marks H C × ℝ) × ℕ
    let B₀ (t : Y) := (hmeas t.2).mk _ t.1
    let B (t : X) : ℝ := (hmeas t.1.2).mk _ (t.1.1, t.2)
    have hB₀ : Measurable B₀ :=
      measurable_from_prod_countable_left fun j => (hmeas j).measurable_mk
    have hB : Measurable B := @Measurable.comp X Y ℝ _ _ _ B₀
      (fun t => ((t.1.1, t.2), t.1.2)) hB₀
      ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
    exact ⟨B, hB, ae_draws_of_sections μ ν H fun j _ => (hmeas j).ae_eq_mk⟩
  have heq : ∀ᵐ t ∂σ, A t ∈ Icc 0 s.M₀ ∧ g (U (T t)) ∈ Icc 0 s.M₀ ∧
      (¬ CodingRecenterSpec.wrap P H i.val t.1.1 t.2.2 → A t = g (U (T t))) := by
    filter_upwards [hrisk, hT.quasiMeasurePreserving.ae hUAE,
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (ae_auxiliary H))]
      with t ht hg' hd
    refine ⟨ht.1, hgI _, fun hw => ?_⟩
    change g (U (T t)) = _ at hg'
    rw [hg']
    have hz : P.z (shift P (i.val : ℤ) t.1.1) = P.z t.1.1 + (i.val : ProfiniteInt) :=
      z_shift_nat P i.val t.1.1
    change s.rho (P.z t.1.1 + (i.val : ProfiniteInt)) * _ = _
    have hd' : t.1.2 ∈ auxiliaryFactors H := hd
    have hds : (d t.1.2).val ∈ auxiliaryFactors H := by
      change (CodingPosteriorSpec.positiveScale t.1.2).val ∈ auxiliaryFactors H
      rwa [aux_scale hd']
    have hstable := stable_seed (P := P) s hb hds hsep' (shift P (i.val : ℤ) t.1.1)
    change s.rho (P.z (U (T t)).1) = _ at hstable
    rw [hstable, hz, ht.2 hw]
  have hWT (t : X) : W t.1 t.2.1 * g (U (T t)) = G (T t) := by
    have hz : P.z (y (T t).1) =
        P.z (y t.1) + (((i.val : ℤ) * (b.val : ℤ) * ((d t.1.2).val : ℤ) : ℤ) : ProfiniteInt) := by
      change P.z (upperSample P b (d t.1.2) (shift P (i.val : ℤ) t.1.1)) = _
      rw [upperSample, ← shift_dilate P (b * d t.1.2)]
      rw [show (i.val : ℤ) * ((b * d t.1.2 : ℕ+).val : ℤ) =
        (i.val * (b * d t.1.2 : ℕ+).val : ℕ) by push_cast; rfl, z_shift_nat]
      push_cast
      simp [y, upperSample, mul_assoc]
    change W t.1 t.2.1 * g (U (T t)) =
      rowWeight H C D b.val (d t.1.2).val (P.z (y (T t).1)) F t.2.1 * g (U (T t))
    rw [hz, recentered_rowWeight]
    rfl
  have hWA : AEMeasurable (fun t : X => W t.1 t.2.1 * A t) σ :=
    ((hW.comp (measurable_fst.prodMk measurable_snd.fst)).aemeasurable).mul hAmeas
  have hAi : Integrable (fun t : X => W t.1 t.2.1 * A t) σ := by
    apply Integrable.of_bound hWA.aestronglyMeasurable ((markProbability H D)⁻¹ ^ (offsets s.n).card * s.M₀)
    filter_upwards [hrisk] with t ht
    rw [norm_mul, Real.norm_of_nonneg (hWR t.1 t.2.1).1, Real.norm_of_nonneg ht.1.1]
    exact mul_le_mul (hWR t.1 t.2.1).2 ht.1.2 ht.1.1 (by positivity)
  have hA'i : Integrable (fun t : X => W t.1 t.2.1 * g (U (T t))) σ := by
    simp_rw [hWT]
    apply Integrable.of_bound (hG.comp hT.measurable).aestronglyMeasurable
      ((markProbability H D)⁻¹ ^ F.card * s.M₀)
    exact Eventually.of_forall fun t => by
      have hw := row_bounds b.val (d (T t).1.2).val F hθ hθ₁ (P.z (y (T t).1)) (T t).2.1
      change ‖rowWeight H C D b.val (d (T t).1.2).val (P.z (y (T t).1)) F
        (T t).2.1 * g (U (T t))‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg hw.1, Real.norm_of_nonneg (hgI _).1]
      exact mul_le_mul hw.2 (hgI _).2 (hgI _).1 (by positivity)
  have hWrap := integral_diff_le_wrap P (auxiliaryLaw H) κ H s.n i.val hH i.isLt W hW
    s.M₀ hM (fun x w => (hWR x w).1) hmean A (g ∘ U ∘ T) hAi hA'i heq
  have hGA : (∫ t, W t.1 t.2.1 * g (U (T t)) ∂σ) = ∫ t, G t ∂σ := by
    simp_rw [hWT]
    exact (hT.map_eq ▸ integral_map hT.measurable.aemeasurable hG.aestronglyMeasurable).symm
  have hassoc := measurePreserving_prodAssoc μ (auxiliaryLaw H) ν
  have hTarget : targetMean O s H C D b i = ∫ t, W t.1 t.2.1 * A t ∂σ := by
    let f (t : Ω × ℕ × Marks H C × ℝ) := W (t.1, t.2.1) t.2.2.1 * A ((t.1, t.2.1), t.2.2)
    have hf : targetMean O s H C D b i = ∫ t, f t ∂μ.prod ((auxiliaryLaw H).prod ν) := by
      unfold targetMean
      simp only [f, W, A, y, d, mul_assoc, sampleLaw, μ, ν, κ, CodingRecenterSpec.unitCutoff]
    exact hf.trans (hassoc.integral_comp' f).symm
  let J := CodingPosteriorSpec.joint Q H b.val
  letI : IsProbabilityMeasure J := joint_probability Q H b.val hne
  let μ' := CodingPosteriorSpec.sampleLaw Q H b.val
  let V (t : X) := (CodingPosteriorSpec.sample Q b.val t.1, t.2)
  have hv : MeasurePreserving V σ (J.prod ν) :=
    (show MeasurePreserving (CodingPosteriorSpec.sample Q b.val) (μ.prod (auxiliaryLaw H)) J from
      ⟨measurable_sample Q b.val, rfl⟩).prod (MeasurePreserving.id ν)
  have huv : ∀ᵐ t ∂σ, t.1.2 ∈ auxiliaryFactors H ∧ (V t).1.1 = (U t).1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_auxiliary H))] with t hd
    have hd' : t.1.2 ∈ auxiliaryFactors H := hd
    refine ⟨hd', ?_⟩
    change P.D (CodingPosteriorSpec.positiveScale (b.val * t.1.2)) t.1.1 =
      P.D (b * CodingPosteriorSpec.positiveScale t.1.2) t.1.1
    rw [joint_scale hd' b]
  let R (t : X) := rowWeight H C D b.val t.1.2 (P.z t.1.1) F t.2.1 * g (t.1.1, t.2)
  have hR : Measurable R := by
    apply Measurable.mul _ (hg.comp (measurable_fst.fst.prodMk measurable_snd))
    exact row_measurable_comp b.val F hθ hθ₁
      (z := fun t : X => P.z t.1.1) (w := fun t => t.2.1) (d := fun t => t.1.2)
      (P.measurable_z.comp measurable_fst.fst) measurable_snd.fst measurable_fst.snd
  have hGJ : (∫ t, G t ∂σ) = ∫ t, R t ∂J.prod ν := by
    rw [← hv.map_eq, integral_map hv.measurable.aemeasurable hR.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [huv] with t ht
    change rowWeight H C D b.val (CodingPosteriorSpec.positiveScale t.1.2).val
      (P.z (U t).1) F t.2.1 * g (U t) =
      rowWeight H C D b.val t.1.2 (P.z (V t).1.1) F t.2.1 *
        g ((V t).1.1, t.2)
    rw [ht.2, aux_scale ht.1]
  have hOff := averaging_offOrigin P hb hsep hne F (zero_mem_centeredOffsets i) hθ hθ₁
    g hg s.M₀ hM hgI
  obtain ⟨hW₀, _⟩ := origin_bounded (H := H) (C := C) (D := D) b.val hθ hθ₁
  have hOrigin : originMean O s H C D b = ∫ t, W₀ t * g t ∂μ'.prod ν := by
    have hwg : Measurable (fun t => W₀ t * g t) :=
      (hW₀.comp ((P.measurable_z.comp measurable_fst).prodMk measurable_snd.fst)).mul hg
    have hv' : MeasurePreserving (fun t : X => ((V t).1.1, t.2)) σ (μ'.prod ν) :=
      ((show MeasurePreserving (Prod.fst : Ω × ℕ → Ω) J μ' from
        ⟨measurable_fst, rfl⟩).prod (MeasurePreserving.id ν)).comp hv
    let f (t : Ω × ℕ × Marks H C × ℝ) :=
      W₀ (y (t.1, t.2.1), t.2.2) * s.rho (P.z t.1) *
        originEnergy O H C t.2.2.1 b (y (t.1, t.2.1)) t.2.2.2
    have hf : originMean O s H C D b = ∫ t, f t ∂μ.prod ((auxiliaryLaw H).prod ν) := rfl
    rw [hf, ← hassoc.integral_comp' f, ← hv'.map_eq,
      integral_map hv'.measurable.aemeasurable hwg.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [huv, hUAE] with t ht ht'
    change g (U t) = _ at ht'
    change t.1.2 ∈ auxiliaryFactors H ∧ (V t).1.1 = (U t).1 at ht
    change W₀ (U t) * s.rho (P.z t.1.1) * originEnergy O H C t.2.1 b (U t).1 t.2.2 =
      W₀ ((V t).1.1, t.2) * g ((V t).1.1, t.2)
    rw [ht.2]
    change _ = W₀ (U t) * g (U t)
    rw [ht']
    have hds : (d t.1.2).val ∈ auxiliaryFactors H := by
      change (CodingPosteriorSpec.positiveScale t.1.2).val ∈ auxiliaryFactors H
      rw [aux_scale ht.1]
      exact ht.1
    have hstable := stable_seed (P := P) s hb hds hsep' t.1.1
    change s.rho (P.z (U t).1) = _ at hstable
    rw [hstable, mul_assoc]
  change |(∫ t : X, W t.1 t.2.1 * A t ∂σ) -
    (∫ t : X, W t.1 t.2.1 * g (U (T t)) ∂σ)| ≤ _ at hWrap
  rw [← hTarget, hGA, hGJ] at hWrap
  rw [hOrigin]
  exact (abs_sub_le _ (∫ t, R t ∂J.prod ν) _).trans (add_le_add hWrap hOff)

theorem centeredEnergy : centeredEnergyStatement := by
  intro Ω mΩ P O s C D hD hC ε hε
  let δ := ε / (2 * s.M₀)
  have hM : 0 < s.M₀ := zero_lt_one.trans_le s.M₀_ge_one
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hw := (CodingRecenter.wrapLimit s.n).eventually
    (Iio_mem_nhds (show 0 < ENNReal.ofReal δ from ENNReal.ofReal_pos.mpr hδ))
  have hn := CodingOverlap.unbiasedWeights (offsets s.n) (zero_mem_offsets s.n_pos) C D hD hC
  filter_upwards [hw, centeredOffsets_eventually (n := s.n) C D hD hC δ hδ, hn,
    CodingBins.separatedPrimes C D hD hC s.primes, CodingBins.validDraws C D hD hC,
    eventually_gt_atTop (0 : ℕ), logHeight_atTop.eventually_gt_atTop 1] with
    H hwrap hmix hnorm hsep hvalid hH hL b hb i
  have hθ := markProbability_bounds (D := D) hL (by linarith)
  have h := centered_estimate O s H C D b i hb hH hsep.1 hsep.2.1
    (fun p hp => Nat.cast_le.mpr (hsep.2.2 p (Finset.mem_union_left _ hp)))
    hvalid.2.2.1 hθ.1 hθ.2
    (fun d hd z => (hnorm b.val d hb hd z).2)
  have hw' : (CodingRecenterSpec.wrapBound H s.n).toReal ≤ δ := by
    simpa [ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt hwrap)
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hw' hM.le)
    (mul_le_mul_of_nonneg_left (hmix i P b.val hb) hM.le)).trans_eq ?_)
  dsimp [δ]
  field_simp
  ring

end
end OrdinaryV89.CodingCenterEnergy
