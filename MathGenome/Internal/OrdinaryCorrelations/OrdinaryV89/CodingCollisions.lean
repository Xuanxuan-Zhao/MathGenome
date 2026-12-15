import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCollisions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSelections
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingCollisions

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingHitsSpec CodingRiskSpec
  CodingSelectionsSpec CodingSeedSpec CodingCollisionsSpec

noncomputable section

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open private bernoulli_moments from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
open private walkLength_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws
open private markProbability_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
open private hit_bounded sample_probability marks_probability average_bounds
  offOrigin_bounds adaptive_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing
open private Bounded from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_hit (p : Nat.Primes) (j : ℤ) :
    MeasurableSet {z : ProfiniteInt | ProfiniteInt.Divides p.val (z + (j : ProfiniteInt))} :=
  (ProfiniteInt.isClopen_residue_fiber p.val 0).1.measurableSet.preimage (by fun_prop)

private theorem measurable_largeHitEvent (H : ℕ) (C : ℝ) :
    MeasurableSet (largeHitEvent H C) := by
  classical
  have hm (j : ℤ) : Measurable (fun z => ((poolHits H C z j).card : ℝ)) := by
    have he (z : ProfiniteInt) : ((poolHits H C z j).card : ℝ) =
        ∑ p : PoolPrime H C, if ProfiniteInt.Divides p.val.val (z + (j : ProfiniteInt))
          then 1 else 0 := by
      rw [poolHits, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro p _
      split <;> simp_all
    simp_rw [he]
    exact Finset.measurable_sum _ fun p _ =>
      measurable_const.ite (measurable_hit p.val j) measurable_const
  have he : largeHitEvent H C = ⋃ j ∈ Finset.Icc (-(H : ℤ)^2) ((H : ℤ)^2),
      {z | logHeight H ^ 2 < ((poolHits H C z j).card : ℝ)} := by
    ext z
    simp [largeHitEvent]
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (hm j)

private theorem eligible_moment {H a : ℕ} {C : ℝ} (j : ℤ) :
    let E := eligiblePrimes H C a
    let R (x : ProfiniteInt) := (E ∩ poolHits H C ((a : ProfiniteInt) * x) j).card
    (∫ x, Real.exp (R x : ℝ) ∂ProfiniteInt.haar) ≤
      Real.exp (Real.exp 1 * CodingBinsSpec.reciprocalMass (pool H C)) := by
  classical
  dsimp only
  let E := eligiblePrimes H C a
  let m (p : E) := p.val.val.val
  letI (p : E) : NeZero (m p) := ⟨p.val.val.property.ne_zero⟩
  letI (p : E) : Fact (m p).Prime := ⟨p.val.val.property⟩
  let r (p : E) : ZMod (m p) := (a : ZMod (m p))⁻¹ * (-(j : ZMod (m p)))
  let U (p : E) : Set (ZMod (m p)) := {r p}
  let S (p : E) := ProfiniteInt.residue (m p) ⁻¹' U p
  have hm : Pairwise (fun (p q : E) => (m p).Coprime (m q)) := by
    intro p q hp
    exact (Nat.coprime_primes p.val.val.property q.val.val.property).2
      (fun h => hp (Subtype.ext (Subtype.ext (Subtype.ext h))))
  have hU (p : E) : MeasurableSet (U p) := (isOpen_discrete _).measurableSet
  have hS (p : E) : MeasurableSet (S p) :=
    (ProfiniteInt.continuous_residue (m p)).measurable (hU p)
  have hi : iIndepSet S ProfiniteInt.haar := by
    apply (iIndepSet_iff_meas_biInter hS).2
    intro s
    exact (ApResidueLaws.coprimeResidues m hm).1.measure_inter_preimage_eq_mul s
      (sets := U) (fun p _ => hU p)
  have hmem (p : E) (x : ProfiniteInt) :
      x ∈ S p ↔ p.val ∈ poolHits H C ((a : ProfiniteInt) * x) j := by
    have ha : ¬ m p ∣ a := (Finset.mem_filter.mp p.property).2
    have ha' : (a : ZMod (m p)) ≠ 0 := fun hz => ha ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    change ProfiniteInt.residue (m p) x = r p ↔ _
    simp only [poolHits, Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ ProfiniteInt.residue (m p)
      ((a : ProfiniteInt) * x + (j : ProfiniteInt)) = 0
    rw [map_add, map_mul, map_natCast, map_intCast, add_eq_zero_iff_eq_neg]
    dsimp [r]
    rw [← div_eq_inv_mul, eq_div_iff_mul_eq ha', mul_comm]
  have hcard (x : ProfiniteInt) :
      (Finset.univ.filter fun p : E => x ∈ S p).card =
        (E ∩ poolHits H C ((a : ProfiniteInt) * x) j).card := by
    refine Finset.card_bij (fun p _ => p.val) ?_ (fun p _ q _ h => Subtype.ext h) ?_
    · intro p hp
      exact Finset.mem_inter.mpr ⟨p.property, (hmem p x).mp (Finset.mem_filter.mp hp).2⟩
    · intro p hp
      let q : E := ⟨p, (Finset.mem_inter.mp hp).1⟩
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem q x).mpr
        (Finset.mem_inter.mp hp).2⟩, rfl⟩
  letI := ProfiniteInt.haar_probability
  have h := (bernoulli_moments S hS hi (Real.exp 1)
    (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))).1
  simp_rw [hcard, ← Real.exp_nat_mul, mul_one] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have he (p : E) : ProfiniteInt.haar.real (S p) = (m p : ℝ)⁻¹ := by
    change (ProfiniteInt.haar {x | ProfiniteInt.residue (m p) x = r p}).toReal = _
    rw [ProfiniteInt.haar_residue_mass, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [he, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  unfold CodingBinsSpec.reciprocalMass
  refine Finset.sum_le_sum_of_injOn (fun p : E => p.val.val)
    (fun p _ q _ h => Subtype.ext (Subtype.ext h)) ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact q.val.property

open private auxiliary_product prime_dvd_product from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private scale_val from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior

private theorem forced_card {H b d : ℕ} {C : ℝ}
    (hb : AdmissibleMultiplier H C b) (hd : d ∈ auxiliaryFactors H)
    (hdis : Disjoint (pool H C) (auxiliaryPrimes H)) :
    ((Finset.univ \ eligiblePrimes H C (b * d)).card : ℕ) ≤ walkLength H C := by
  classical
  obtain ⟨k, hk, steps, hsteps⟩ := hb
  obtain ⟨A, hA, _, hprod⟩ := auxiliary_product hd
  let F : Finset (PoolPrime H C) := Finset.univ.image steps
  refine (Finset.card_le_card (t := F) ?_).trans
    ((Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))).trans (by simpa using hk))
  intro p hp
  have hpd : ¬ p.val.val ∣ d := by
    rw [← hprod, prime_dvd_product]
    exact fun hm => Finset.disjoint_left.mp hdis p.property (hA hm)
  have hpb : p.val.val ∣ b := by
    simpa [eligiblePrimes, p.val.property.dvd_mul, hpd] using hp
  rw [← hsteps, p.val.property.prime.dvd_finsetProd_iff] at hpb
  obtain ⟨t, _, ht⟩ := hpb
  apply Finset.mem_image.mpr
  exact ⟨t, Finset.mem_univ _, Subtype.ext (Subtype.ext
    (((steps t).val.property.dvd_iff_eq p.val.property.ne_one).mp ht))⟩

private theorem largeHit_haar {H a : ℕ} {C : ℝ} {B : ℝ}
    (hH : 1 ≤ H) (hB : CodingBinsSpec.reciprocalMass (pool H C) ≤ B)
    (hf : ((Finset.univ \ eligiblePrimes H C a).card : ℝ) ≤ logHeight H ^ 2 / 2) :
    ProfiniteInt.haar ((fun x : ProfiniteInt => (a : ProfiniteInt) * x) ⁻¹' largeHitEvent H C)
      ≤ ENNReal.ofReal ((3 * Real.exp (Real.exp 1 * B)) * (H : ℝ)^2 *
        Real.exp (-(logHeight H)^2 / 2)) := by
  classical
  letI := ProfiniteInt.haar_probability
  let E := eligiblePrimes H C a
  let f (x : ProfiniteInt) := (a : ProfiniteInt) * x
  let A (j : ℤ) := {x | logHeight H ^ 2 < ((poolHits H C (f x) j).card : ℝ)}
  let T := Finset.Icc (-(H : ℤ)^2) ((H : ℤ)^2)
  let M := Real.exp (Real.exp 1 * B) * Real.exp (-(logHeight H)^2 / 2)
  have hcount (K : Finset (PoolPrime H C)) (j : ℤ) :
      Measurable (fun x => ((K ∩ poolHits H C (f x) j).card : ℝ)) := by
    have he (x : ProfiniteInt) : ((K ∩ poolHits H C (f x) j).card : ℝ) =
        ∑ p ∈ K, if ProfiniteInt.Divides p.val.val (f x + (j : ProfiniteInt)) then 1 else 0 := by
      have heq : K ∩ poolHits H C (f x) j =
          K.filter (fun p => ProfiniteInt.Divides p.val.val (f x + (j : ProfiniteInt))) := by
        ext p
        simp [poolHits]
      rw [heq, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro p _
      split <;> simp_all
    simp_rw [he]
    exact Finset.measurable_sum _ fun p _ =>
      measurable_const.ite ((measurable_hit p.val j).preimage (by fun_prop)) measurable_const
  have hAj (j : ℤ) : ProfiniteInt.haar (A j) ≤ ENNReal.ofReal M := by
    let R (x : ProfiniteInt) : ℝ := ((E ∩ poolHits H C (f x) j).card : ℝ)
    have hmA : MeasurableSet (A j) :=
      measurableSet_lt measurable_const (by simpa only [Finset.univ_inter] using hcount Finset.univ j)
    have hR : Measurable R := hcount E j
    have hint : Integrable (fun x => Real.exp (R x)) ProfiniteInt.haar := by
      apply Integrable.of_bound (Real.continuous_exp.measurable.comp hR).aestronglyMeasurable
        (Real.exp E.card)
      filter_upwards [] with x
      change ‖Real.exp (R x)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by
        dsimp [R]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
    have hle (x : ProfiniteInt) : (A j).indicator (fun _ => (1:ℝ)) x ≤
        Real.exp (-(logHeight H)^2 / 2) * Real.exp (R x) := by
      by_cases hx : x ∈ A j
      · rw [Set.indicator_of_mem hx, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
        let K := poolHits H C (f x) j
        have hsplit : K.card ≤ (E ∩ K).card + (Finset.univ \ E).card := by
          rw [← Finset.card_sdiff_add_card_inter K E, Finset.inter_comm E K, add_comm]
          have hs : K \ E ⊆ Finset.univ \ E :=
            fun p hp => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hp).2⟩
          have hh := Finset.card_le_card hs
          omega
        have hcast : (K.card : ℝ) ≤ R x + ((Finset.univ \ E).card : ℝ) := by
          dsimp [R, K]
          exact_mod_cast hsplit
        change logHeight H ^ 2 < (K.card : ℝ) at hx
        linarith
      · rw [Set.indicator_of_notMem hx]
        positivity
    have hb := integral_mono ((integrable_const (1:ℝ)).indicator hmA) (hint.const_mul _) hle
    change (∫ x, (A j).indicator 1 x ∂ProfiniteInt.haar) ≤ _ at hb
    rw [integral_indicator_one hmA, integral_const_mul] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_left
      ((eligible_moment (H := H) (a := a) (C := C) j).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _))))
      (Real.exp_nonneg (-(logHeight H)^2 / 2)))
    rw [mul_comm] at hb'
    rw [← ENNReal.ofReal_toReal (measure_ne_top ProfiniteInt.haar (A j))]
    exact ENNReal.ofReal_le_ofReal hb' 
  have hset : f ⁻¹' largeHitEvent H C = ⋃ j ∈ T, A j := by
    ext x
    simp [largeHitEvent, T, A]
  have hT : (T.card : ℝ) ≤ 3 * (H : ℝ)^2 := by
    have hh : (T.card : ℤ) = 2 * (H : ℤ)^2 + 1 := by
      dsimp [T]
      have hl : -(H : ℤ)^2 ≤ (H : ℤ)^2 + 1 := by nlinarith [sq_nonneg (H : ℤ)]
      rw [Int.card_Icc_of_le _ _ hl]
      ring
    have hh' : (T.card : ℝ) = 2 * (H : ℝ)^2 + 1 := by exact_mod_cast hh
    rw [hh']
    have hr : (1 : ℝ) ≤ H := by exact_mod_cast hH
    nlinarith
  change ProfiniteInt.haar (f ⁻¹' largeHitEvent H C) ≤ _
  rw [hset]
  refine (measure_biUnion_finset_le T A).trans ((Finset.sum_le_sum fun j _ => hAj j).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg T.card)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [M]
  calc
    _ ≤ (3 * (H : ℝ)^2) * (Real.exp (Real.exp 1 * B) * Real.exp (-(logHeight H)^2 / 2)) :=
      mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by ring

private theorem map_z (P : PrefixModel Ω) (k : CodingModelSpec.Cutoff) :
    (P.M k).map P.z = ProfiniteInt.haar := by
  have h := congrArg (Measure.map (Prod.snd : ℝ × ProfiniteInt → ProfiniteInt)) (P.joint_law k)
  rw [Measure.map_map measurable_snd (P.measurable_u.prodMk P.measurable_z),
    Measure.map_snd_prod] at h
  have hu : uniformPrefix k univ = 1 := by
    unfold uniformPrefix
    rw [cond_apply measurableSet_Ioc, inter_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr k.property).ne' ENNReal.ofReal_ne_top
  simpa [hu, Function.comp_def] using h

private theorem aux_ae_mem (H : ℕ) :
    ∀ᵐ d ∂auxiliaryLaw H, d ∈ auxiliaryFactors H := by
  classical
  rw [ae_iff]
  simp only [auxiliaryLaw, Measure.smul_apply, Measure.finsetSum_apply]
  rw [Finset.sum_eq_zero]
  · simp
  · intro d hd
    have hnot : d ∉ {x | x ∉ auxiliaryFactors H} := by simpa using hd
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hnot]

private theorem scale_eq (b : ℕ+) {H d : ℕ} (hd : d ∈ auxiliaryFactors H) :
    b * CodingPosteriorSpec.positiveScale d = CodingPosteriorSpec.positiveScale (b.val * d) := by
  apply Subtype.ext
  change b.val * (CodingPosteriorSpec.positiveScale d).val =
    (CodingPosteriorSpec.positiveScale (b.val * d)).val
  rw [scale_val (auxiliaryFactor_pos hd)]
  exact (scale_val (show 0 < b.val * d from Nat.mul_pos b.property (auxiliaryFactor_pos hd))).symm

private theorem row_bounded {H : ℕ} {C D : ℝ} (hθ : 0 < markProbability H D)
    (hθ₁ : markProbability H D ≤ 1) (b d : ℕ) (F : Finset ℤ) :
    Bounded (fun t : ProfiniteInt × Marks H C => rowWeight H C D b d t.1 F t.2) := by
  classical
  refine CodingMixing.Bounded.of_interval (a := 0)
    (b := (markProbability H D)⁻¹ ^ F.card) ?_ ?_
  · refine Finset.measurable_fun_prod _ (fun h _ => ?_)
    obtain ⟨hm, _⟩ := hit_bounded (C := C) b d h hθ hθ₁
    exact hm
  · intro t
    constructor
    · exact Finset.prod_nonneg fun h _ => (average_bounds hθ hθ₁ t.2
        (hitPrimes H C b d t.1 h)).1
    · rw [rowWeight, ← Finset.prod_const]
      exact Finset.prod_le_prod₀
        (fun h _ => (average_bounds hθ hθ₁ t.2 (hitPrimes H C b d t.1 h)).1)
        (fun h _ => (average_bounds hθ hθ₁ t.2 (hitPrimes H C b d t.1 h)).2)

private theorem row_nonneg {H : ℕ} {C D : ℝ} (hθ : 0 < markProbability H D)
    (b d : ℕ) (F : Finset ℤ) (z : ProfiniteInt) (w : Marks H C) :
    0 ≤ rowWeight H C D b d z F w := by
  apply Finset.prod_nonneg
  intro h _
  unfold hitWeight markAverage
  split
  · norm_num
  · exact div_nonneg (Finset.sum_nonneg fun p _ => div_nonneg
      (by split <;> norm_num) hθ.le) (Nat.cast_nonneg _)

private theorem mem_offsets {n : ℕ} {i : ℤ} : i ∈ offsets n ↔ 0 ≤ i ∧ i < (n : ℤ) := by
  simp [offsets]

private theorem measurable_upper (P : PrefixModel Ω) (b : ℕ+) :
    Measurable (fun X : Ω × ℕ => upperSample P b (CodingPosteriorSpec.positiveScale X.2) X.1) :=
  measurable_from_prod_countable_left fun d => by
    change Measurable (P.D (b * CodingPosteriorSpec.positiveScale d))
    exact P.measurable_D _

private theorem weighted_event {H : ℕ} {C D : ℝ} (P : PrefixModel Ω) (b : ℕ+) (F : Finset ℤ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (hn : ∀ᵐ d ∂ν, ∀ z : ProfiniteInt,
      (∫ w, rowWeight H C D b.val (CodingPosteriorSpec.positiveScale d).val z
        F w ∂marksLaw H C D) = 1)
    (A : Set (Ω × ℕ)) (hA : MeasurableSet A) :
    let μ := (P.M CodingRecenterSpec.unitCutoff).prod (ν.prod ((marksLaw H C D).prod offsetLaw))
    let W (X : Ω × ℕ × Marks H C × ℝ) :=
      let d := CodingPosteriorSpec.positiveScale X.2.1
      ENNReal.ofReal (rowWeight H C D b.val d.val (P.z (upperSample P b d X.1)) F X.2.2.1)
    let E := {X : Ω × ℕ × Marks H C × ℝ | (X.1, X.2.1) ∈ A}
    (∫⁻ X, E.indicator W X ∂μ) = μ E := by
  classical
  letI := P.probability CodingRecenterSpec.unitCutoff
  letI := CodingRisk.offsetLaw_probability
  letI := marks_probability (C := C) hθ hθ₁
  dsimp only
  let κ := (marksLaw H C D).prod offsetLaw
  let E : Set (Ω × ℕ × Marks H C × ℝ) := {X | (X.1, X.2.1) ∈ A}
  let W (X : Ω × ℕ × Marks H C × ℝ) :=
    let d := CodingPosteriorSpec.positiveScale X.2.1
    ENNReal.ofReal (rowWeight H C D b.val d.val (P.z (upperSample P b d X.1)) F X.2.2.1)
  have hE : MeasurableSet E := hA.preimage (measurable_fst.prodMk measurable_snd.fst)
  have hW : Measurable W := by
    let g (X : (Ω × Marks H C) × ℕ) :=
      let d := CodingPosteriorSpec.positiveScale X.2
      ENNReal.ofReal (rowWeight H C D b.val d.val (P.z (upperSample P b d X.1.1)) F X.1.2)
    have hg : Measurable g := by
      apply measurable_from_prod_countable_left
      intro k
      let d := CodingPosteriorSpec.positiveScale k
      obtain ⟨hm, _⟩ := row_bounded (C := C) hθ hθ₁ b.val d.val F
      exact (hm.comp ((P.measurable_z.comp ((P.measurable_D (b * d)).comp measurable_fst)).prodMk
        measurable_snd)).ennreal_ofReal
    let reindex (X : Ω × ℕ × Marks H C × ℝ) : (Ω × Marks H C) × ℕ :=
      ((X.1, X.2.2.1), X.2.1)
    change Measurable (g ∘ reindex)
    exact hg.comp (by unfold reindex; fun_prop)
  have hn' (x : Ω) : ∀ᵐ d ∂ν,
      (∫⁻ t : Marks H C × ℝ, W (x, d, t) ∂κ) = 1 := by
    filter_upwards [hn] with k hk
    let d := CodingPosteriorSpec.positiveScale k
    let y := upperSample P b d x
    let f := rowWeight H C D b.val d.val (P.z y) F
    have hf : Integrable f (marksLaw H C D) :=
      ((row_bounded hθ hθ₁ b.val d.val F).comp (measurable_const.prodMk measurable_id)).integrable _
    change (∫⁻ t : Marks H C × ℝ, ENNReal.ofReal (f t.1) ∂κ) = 1
    have hm : Measurable (fun t : Marks H C × ℝ => ENNReal.ofReal (f t.1)) := by
      obtain ⟨hm, _⟩ := row_bounded (C := C) hθ hθ₁ b.val d.val F
      exact (hm.comp (measurable_const.prodMk measurable_fst)).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ (row_nonneg hθ _ _ _ _)), hk]
    simp
  change (∫⁻ X, E.indicator W X ∂(P.M _).prod (ν.prod κ)) = _
  have h1 : Measurable (E.indicator (1 : Ω × ℕ × Marks H C × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hE
  rw [← lintegral_indicator_one hE, lintegral_prod _ (hW.indicator hE).aemeasurable,
    lintegral_prod _ h1.aemeasurable]
  apply lintegral_congr
  intro x
  have hm (F : Ω × ℕ × Marks H C × ℝ → ℝ≥0∞) (hF : Measurable F) :
      Measurable (fun t : ℕ × Marks H C × ℝ => F (x,t)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ (hm _ (hW.indicator hE)).aemeasurable,
    lintegral_prod _ (hm _ h1).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hn' x] with d hd
  by_cases h : (x,d) ∈ A
  · simpa [E, h] using hd
  · simp [E, h]

private theorem walk_small (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ H : ℕ in atTop, (walkLength H C : ℝ) ≤ logHeight H ^ 2 / 2 := by
  have hlim : Tendsto (fun H : ℕ => logLogHeight H) atTop atTop :=
    Real.tendsto_log_atTop.comp logHeight_atTop
  filter_upwards [hlim.eventually_ge_atTop 1, logHeight_atTop.eventually_gt_atTop 1] with H hℓ hL
  have h := walkLength_bound hL (lt_of_lt_of_le zero_lt_one hC)
  have ha : 1 ≤ C * logLogHeight H := by nlinarith
  have hb : (walkLength H C : ℝ) ≤ (walkLength H C : ℝ) * (C * logLogHeight H) := by
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) ha
  nlinarith [hb.trans h]

theorem largeHitBound : largeHitBoundStatement := by
  classical
  intro C D hD hCD n
  let B := Real.log 2 + 1
  have hmass := (CodingBins.poolMassLimit C D hD hCD).eventually_le_const
    (show Real.log 2 < B by dsimp [B]; linarith)
  let K := 3 * Real.exp (Real.exp 1 * B)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have hnorm := CodingOverlap.unbiasedWeights (insert 0 (offsets n)) (by simp) C D hD hCD
  filter_upwards [eventually_ge_atTop (1 : ℕ), logHeight_atTop.eventually_gt_atTop 1,
    CodingBins.validDraws C D hD hCD, CodingBins.separatedPrimes C D hD hCD ∅,
    walk_small C (by linarith), hmass, hnorm] with H hH hL hvalid hsep hwalk hmass hnorm
  intro Ω mΩ P b hb
  dsimp only
  letI := hvalid.2.2.2.2.2.1
  letI := P.probability CodingRecenterSpec.unitCutoff
  letI := CodingRisk.offsetLaw_probability
  obtain ⟨hθ,hθ₁⟩ := markProbability_bounds hL (show 0 ≤ D by linarith)
  letI := marks_probability (C := C) hθ hθ₁
  let A : Set (Ω × ℕ) := {X | P.z (upperSample P b
    (CodingPosteriorSpec.positiveScale X.2) X.1) ∈ largeHitEvent H C}
  have hA : MeasurableSet A :=
    (measurable_largeHitEvent H C).preimage (P.measurable_z.comp (measurable_upper P b))
  have hn : ∀ᵐ d ∂auxiliaryLaw H, ∀ z : ProfiniteInt,
      (∫ w, rowWeight H C D b.val (CodingPosteriorSpec.positiveScale d).val z
        (offsets n) w ∂marksLaw H C D) = 1 := by
    filter_upwards [aux_ae_mem H] with d hd z
    rw [scale_val (auxiliaryFactor_pos hd)]
    by_cases hn : n = 0
    · simp [hn, offsets, rowWeight]
    · have hx : 0 ∈ offsets n := mem_offsets.mpr ⟨le_rfl, by omega⟩
      simpa [Finset.insert_eq_of_mem hx] using (hnorm b.val d hb hd z).2
  have hw := weighted_event P b (offsets n) (auxiliaryLaw H) hθ hθ₁ hn A hA
  dsimp only at hw
  have hbound :
      sampleLaw P H C D {X | (X.1, X.2.1) ∈ A} ≤
        ENNReal.ofReal (K * (H : ℝ)^2 * Real.exp (-(logHeight H)^2 / 2)) := by
    let k := CodingRecenterSpec.unitCutoff
    let ν := auxiliaryLaw H
    let κ := (marksLaw H C D).prod offsetLaw
    let E : Set (Ω × ℕ × Marks H C × ℝ) := {X | (X.1, X.2.1) ∈ A}
    have hE : MeasurableSet E := hA.preimage (measurable_fst.prodMk measurable_snd.fst)
    have heq : sampleLaw P H C D E = ((P.M k).prod ν) A := by
      have hm := measurePreserving_prodAssoc (P.M k) ν κ
      have he : (MeasurableEquiv.prodAssoc : (Ω × ℕ) × (Marks H C × ℝ) ≃ᵐ
        Ω × ℕ × (Marks H C × ℝ)) ⁻¹' E = A ×ˢ Set.univ := by
        ext X
        change X.1 ∈ A ↔ X.1 ∈ A ∧ X.2 ∈ (Set.univ : Set (Marks H C × ℝ))
        simp
      change ((P.M k).prod (ν.prod κ)) E = _
      rw [← hm.map_eq, Measure.map_apply hm.measurable hE, he, Measure.prod_prod, measure_univ,
        mul_one]
    change sampleLaw P H C D E ≤ _
    rw [heq, Measure.prod_apply_symm hA]
    calc
      _ ≤ ∫⁻ d, ENNReal.ofReal (K * (H : ℝ)^2 * Real.exp (-(logHeight H)^2 / 2)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [aux_ae_mem H] with d hd
        let a := b.val * d
        let f (z : ProfiniteInt) := (a : ProfiniteInt) * z
        have hh := largeHit_haar (H := H) (a := a) (C := C) hH hmass
          ((by exact_mod_cast forced_card hb hd hsep.1 : _ ≤ (walkLength H C : ℝ)).trans hwalk)
        have hset : (fun x : Ω => (x,d)) ⁻¹' A = P.z ⁻¹' (f ⁻¹' largeHitEvent H C) := by
          ext x
          simp [A, f, upperSample, a, P.dilate_z, scale_val (auxiliaryFactor_pos hd)]
        rw [hset, ← Measure.map_apply P.measurable_z
          ((measurable_largeHitEvent H C).preimage (by fun_prop)), map_z]
        exact hh
      _ = _ := by simp
  constructor
  · exact hbound
  · exact hw.le.trans hbound

open private z_shift_nat from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter

private def translatedOffsets (n i : ℕ) : Finset ℤ :=
  (offsets n).map (Equiv.subRight (i : ℤ)).toEmbedding

private theorem mem_translatedOffsets {n i : ℕ} {h : ℤ} :
    h ∈ translatedOffsets n i ↔ h + (i : ℤ) ∈ offsets n := by
  unfold translatedOffsets
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,hj,he⟩
    change j - (i : ℤ) = h at he
    rwa [show h + (i : ℤ) = j by omega]
  · exact fun hj => ⟨h + (i : ℤ),hj, by
      change h + (i : ℤ) - (i : ℤ) = h
      omega⟩

private theorem hit_translate {H : ℕ} {C : ℝ} (b d : ℕ+) (z : ProfiniteInt)
    (i h : ℤ) :
    hitPrimes H C b.val d.val
      (z + ((i * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt)) h =
      hitPrimes H C b.val d.val z (h + i) := by
  ext p
  rw [CodingHits.memHitPrimes H C, CodingHits.memHitPrimes H C]
  rw [add_assoc, ← Int.cast_add]
  rw [show i * (b.val : ℤ) * (d.val : ℤ) + h * (b.val : ℤ) * (d.val : ℤ) =
    (h + i) * (b.val : ℤ) * (d.val : ℤ) by ring]

private theorem row_translate {H : ℕ} {C D : ℝ} (b d : ℕ+) (z : ProfiniteInt)
    (n i : ℕ) (w : Marks H C) :
    rowWeight H C D b.val d.val
      (z + (((i : ℤ) * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt))
      (translatedOffsets n i) w =
    rowWeight H C D b.val d.val z (offsets n) w := by
  classical
  unfold rowWeight translatedOffsets
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro h hh
  change markAverage D w (hitPrimes H C b.val d.val _ (h - i)) =
    markAverage D w (hitPrimes H C b.val d.val z h)
  rw [hit_translate, sub_add_cancel]

private theorem group_card {P : PrefixModel Ω} {H : ℕ} {C : ℝ} {w : Marks H C}
    {y : Ω} {ξ r : ℝ}
    (hwin : ∀ j ∈ window P H y ξ, j ∈ Finset.Icc (-(H : ℤ)^2) ((H : ℤ)^2))
    (hlarge : P.z y ∉ largeHitEvent H C) :
    ((groupPrimes P H C w y ξ r).card : ℝ) ≤ logHeight H ^ 2 := by
  classical
  unfold groupPrimes
  split
  next h =>
    let j := (scoreGroup P H C w y ξ r).min' h
    have hj := (Finset.mem_filter.mp ((scoreGroup P H C w y ξ r).min'_mem h)).1
    have hcard : ((poolHits H C (P.z y) j).card : ℝ) ≤ logHeight H ^ 2 :=
      le_of_not_gt fun hl => hlarge ⟨j, hwin j hj, hl⟩
    refine le_trans ?_ hcard
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
  next h => simp; positivity

private theorem mass_domination {P : PrefixModel Ω} {H b : ℕ} {C D : ℝ}
    (F : Finset ℤ) (h : ℤ) (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (t : Ω × Marks H C) (S : Finset ℝ) (a : ℝ → ℝ)
    (J : ℝ → Finset (PoolPrime H C))
    (ha₀ : ∀ r ∈ S, 0 ≤ a r) (ha₁ : ∑ r ∈ S, a r ≤ 1)
    (hJ : ∀ r ∈ S, ((J r).card : ℝ) ≤ logHeight H ^ 2) :
    let Q := P.toPrefixData
    (∑ d ∈ auxiliaryFactors H, (CodingPosteriorSpec.posterior Q H b t.1 d).toReal *
      offOriginWeight H C D b d (P.z t.1) F t.2 *
      (∑ r ∈ S, a r * (if (J r ∩ hitPrimes H C b d (P.z t.1) h).Nonempty then 1 else 0))) ≤
      CodingMixingSpec.adaptiveMass Q H C D b F h t := by
  classical
  dsimp only
  let Q := P.toPrefixData
  let val (d : ℕ) := (CodingPosteriorSpec.posterior Q H b t.1 d).toReal *
    offOriginWeight H C D b d (P.z t.1) F t.2
  let K (r : ℝ) := J r ∩ eligiblePrimes H C b
  have hK (r : ℝ) (hr : r ∈ S) :
      K r ⊆ eligiblePrimes H C b ∧ ((K r).card : ℝ) ≤ logHeight H ^ 2 :=
    ⟨Finset.inter_subset_right, (Nat.cast_le.mpr
      (Finset.card_le_card Finset.inter_subset_left : (K r).card ≤ (J r).card)).trans (hJ r hr)⟩
  have eq_inter (d : ℕ) (r : ℝ) :
      ((J r ∩ hitPrimes H C b d (P.z t.1) h).Nonempty) ↔
        (hitPrimes H C b d (P.z t.1) h ∩ K r).Nonempty := by
    have hs : hitPrimes H C b d (P.z t.1) h ⊆ eligiblePrimes H C b := Finset.filter_subset _ _
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨hpJ,hpH⟩ := Finset.mem_inter.mp hp
      exact ⟨p, Finset.mem_inter.mpr ⟨hpH, Finset.mem_inter.mpr ⟨hpJ, hs hpH⟩⟩⟩
    · rintro ⟨p,hp⟩
      obtain ⟨hpH,hpK⟩ := Finset.mem_inter.mp hp
      exact ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hpK).1, hpH⟩⟩
  have hval (d : ℕ) : 0 ≤ val d :=
    mul_nonneg ENNReal.toReal_nonneg
      ((offOrigin_bounds b d F hθ hθ₁ (P.z t.1,t.2)).1)
  have hbound (r : ℝ) (hr : r ∈ S) :
      CodingMixingSpec.mass Q H C D b F (fun d z =>
        if (hitPrimes H C b d z h ∩ K r).Nonempty then 1 else 0) t ≤
      CodingMixingSpec.adaptiveMass Q H C D b F h t := by
    let I := {A : Finset (PoolPrime H C) //
      A ⊆ eligiblePrimes H C b ∧ (A.card : ℝ) ≤ logHeight H ^ 2}
    let f (A : I) := CodingMixingSpec.mass Q H C D b F (fun d z =>
        if (hitPrimes H C b d z h ∩ A.val).Nonempty then 1 else 0) t
    let A₀ : I := ⟨K r, hK r hr⟩
    change f A₀ ≤ ⨆ A, f A
    refine le_ciSup ?_ A₀
    refine ⟨∑ d ∈ auxiliaryFactors H, val d, ?_⟩
    rintro _ ⟨A, rfl⟩
    apply Finset.sum_le_sum
    intro d hd
    apply mul_le_of_le_one_right (hval d)
    dsimp only
    split <;> norm_num
  change (∑ d ∈ auxiliaryFactors H, val d * ∑ r ∈ S,
    a r * (if (J r ∩ hitPrimes H C b d (P.z t.1) h).Nonempty then 1 else 0)) ≤ _
  calc
    _ = ∑ r ∈ S, a r * CodingMixingSpec.mass Q H C D b F (fun d z =>
          if (hitPrimes H C b d z h ∩ K r).Nonempty then 1 else 0) t := by
      simp only [eq_inter, Finset.mul_sum, CodingMixingSpec.mass]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro d hd
      unfold val Q
      ring
    _ ≤ ∑ r ∈ S, a r * CodingMixingSpec.adaptiveMass Q H C D b F h t :=
      Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hbound r hr) (ha₀ r hr)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left ((adaptive_bounds hθ hθ₁ h t).1.1) ha₁

private theorem tail_tendsto (K : ℝ) :
    Tendsto (fun H : ℕ => K * (H : ℝ)^2 * Real.exp (-(logHeight H)^2 / 2))
      atTop (𝓝 0) := by
  have hF : Tendsto (fun t : ℝ => 2 * t - t^2 / 2) atTop atBot := by
    apply tendsto_atBot_mono' _ _ (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot)
    filter_upwards [eventually_ge_atTop (6 : ℝ)] with x hx
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 6 by linarith)]
  have he := (Real.tendsto_exp_atBot.comp (hF.comp logHeight_atTop)).const_mul K
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with H hH
  have hp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  change K * Real.exp (2 * logHeight H - logHeight H ^ 2 / 2) = _
  rw [sub_eq_add_neg, Real.exp_add, show 2 * logHeight H = logHeight H * 2 by ring,
    show logHeight H * 2 = ((2 : ℕ) : ℝ) * logHeight H by ring, Real.exp_nat_mul]
  unfold logHeight
  rw [Real.exp_log hp]
  ring


open private joint_sum measurable_sample from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior

private theorem posterior_component (P : PrefixModel Ω) {H b : ℕ} {C : ℝ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hn : (auxiliaryFactors H).Nonempty) {d : ℕ} (hd : d ∈ auxiliaryFactors H) :
    let Q := P.toPrefixData
    let κ := (auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹
    κ • CodingPosteriorSpec.scaledLaw Q b d =
      (CodingPosteriorSpec.sampleLaw Q H b).withDensity (fun y =>
        CodingPosteriorSpec.posterior Q H b y d) := by
  classical
  dsimp only
  let Q := P.toPrefixData
  ext A hA
  have hme (e : ℕ) : Measurable (fun y : Ω => (y,e)) := by fun_prop
  rw [withDensity_apply _ hA]
  rw [← (CodingPosterior.posterior P H C b hb hdis hn).2.2 A hA d,
    joint_sum, Measure.finsetSum_apply _ _ _ , Finset.sum_eq_single d]
  · simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hme _)
      (hA.prod (measurableSet_singleton d))]
    simp
  · intro e he hed
    rw [Measure.smul_apply, Measure.map_apply (hme _)
      (hA.prod (measurableSet_singleton d))]
    have hz : (fun y : Ω => (y,e)) ⁻¹' (A ×ˢ {d}) = ∅ := by
      ext y
      simp [hed]
    simp [hz]
  · exact fun h => (h hd).elim

/-- Disintegrate the joint law in the discrete auxiliary coordinate, with an independent
parameter retained in the integrand. -/
private theorem posterior_lintegral {K : Type*} [MeasurableSpace K]
    (κ : Measure K) [IsFiniteMeasure κ]
    (P : PrefixModel Ω) {H b : ℕ} {C : ℝ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hn : (auxiliaryFactors H).Nonempty)
    {f : (Ω × ℕ) × K → ℝ≥0∞} (hf : Measurable f) :
    let Q := P.toPrefixData
    let μ := CodingPosteriorSpec.sampleLaw Q H b
    (∫⁻ X, f X ∂(CodingPosteriorSpec.joint Q H b).prod κ) =
      ∫⁻ T : Ω × K, ∑ d ∈ auxiliaryFactors H,
        CodingPosteriorSpec.posterior Q H b T.1 d * f ((T.1,d),T.2) ∂μ.prod κ := by
  classical
  let Q := P.toPrefixData
  let μ := CodingPosteriorSpec.sampleLaw Q H b
  let G (d : ℕ) (T : Ω × K) := f ((T.1,d),T.2)
  let I (X : Ω × ℕ) := ∫⁻ k, f (X,k) ∂κ
  have hI : Measurable I := hf.lintegral_prod_right'
  have hG (d : ℕ) : Measurable (G d) := hf.comp (by
    change Measurable (fun T : Ω × K => ((T.1,d),T.2))
    fun_prop)
  have hpost := (CodingPosterior.posterior P H C b hb hdis hn).1
  letI := sample_probability Q H b hn
  change _ = ∫⁻ T : Ω × K, ∑ d ∈ auxiliaryFactors H,
    CodingPosteriorSpec.posterior Q H b T.1 d * G d T ∂μ.prod κ
  have hmul (d : ℕ) : Measurable (fun T : Ω × K =>
      CodingPosteriorSpec.posterior Q H b T.1 d * G d T) :=
    ((hpost d).comp measurable_fst).mul (hG d)
  rw [lintegral_prod _ hf.aemeasurable, joint_sum, lintegral_finsetSum_measure,
    lintegral_finsetSum _ (fun d _ => hmul d)]
  apply Finset.sum_congr rfl
  intro d hd
  let c := (auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹
  let μd := CodingPosteriorSpec.scaledLaw Q b d
  let p (x : Ω) := CodingPosteriorSpec.posterior Q H b x d
  have hD := posterior_component P hb hdis hn hd
  change (∫⁻ X, I X ∂c • μd.map (fun y => (y,d))) =
    ∫⁻ T : Ω × K, p T.1 * G d T ∂μ.prod κ
  have hm : Measurable (fun y : Ω => (y,d)) := by fun_prop
  change c • (CodingPosteriorSpec.scaledLaw Q b d) = μ.withDensity p at hD
  have hIp : Measurable (fun x => I (x,d)) := hI.comp hm
  rw [lintegral_smul_measure, lintegral_map hI hm, ← lintegral_smul_measure, hD,
    lintegral_withDensity_eq_lintegral_mul _ (hpost d) hIp]
  rw [lintegral_prod _ (hmul d).aemeasurable]
  apply lintegral_congr
  intro x
  have hg : Measurable (fun k : K => G d (x,k)) :=
    (hG d).comp (by fun_prop)
  exact (lintegral_const_mul _ hg).symm

open private measurable_from_finset from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private hits_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing

private theorem finiteRisk_borel {P : PrefixModel Ω} (O : Observable P) (H : ℕ) :
    ∃ g : ℤ → Finset ℤ → Ω → ℝ, (∀ j A, Measurable (g j A)) ∧
      ∀ᵐ y ∂P.toPrefixData.reference, ∀ j A, g j A y = finiteRisk O H j A y := by
  classical
  have h (j : ℤ) (A : Finset ℤ) : ∃ g : Ω → ℝ, Measurable g ∧
      finiteRisk O H j A =ᵐ[P.toPrefixData.reference] g := by
    apply CodingModel.borel_version P.toPrefixData
      (CodingModel.information_le_completed P.toPrefixData H)
    exact stronglyMeasurable_condExp.measurable.eventuallyMeasurable
  choose g hm he using h
  exact ⟨g, hm, by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro A
    exact (he j A).symm⟩

private theorem positionScore_measurable {P : PrefixModel Ω} {H : ℕ} {C : ℝ} (j : ℤ) :
    Measurable (fun T : Ω × Marks H C × ℝ => positionScore P H C T.2.1 T.1 j) := by
  classical
  let z (T : Ω × Marks H C × ℝ) := P.z T.1 + (j : ProfiniteInt)
  have hz : Measurable z := (P.measurable_z.comp measurable_fst).add measurable_const
  unfold positionScore score
  refine Finset.measurable_sum _ (fun p _ => ?_)
  apply Measurable.add
  · exact ((measurable_pi_apply p).comp measurable_snd.fst).ite
      ((measurable_hit p.val j).preimage (P.measurable_z.comp measurable_fst)) measurable_const
  · exact (measurable_of_countable (fun n : ℕ => ((n - 1 : ℕ) : ℝ))).comp
      ((CodingDraws.measurable_valuationNat p.val).comp hz)

private theorem window_measurable {P : PrefixModel Ω} {H : ℕ} {C : ℝ} :
    Measurable (fun T : Ω × Marks H C × ℝ => window P H T.1 T.2.2) := by
  apply measurable_finset_iff.mpr
  intro j
  simp_rw [CodingRisk.mem_window P H]
  have hu : Measurable (fun T : Ω × Marks H C × ℝ => (H : ℝ) * P.u T.1) :=
    (P.measurable_u.comp measurable_fst).const_mul _
  exact ((hu.neg.mul measurable_snd.snd).le' measurable_const).and
    (measurable_const.lt (hu.mul (measurable_const.sub measurable_snd.snd)))

private theorem chain_sum_measurable {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    (f : (Ω × Marks H C × ℝ) × ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun T : Ω × Marks H C × ℝ =>
      ∑ r ∈ scoreLevels P H C T.2.1 T.1 T.2.2, f (T,r)) := by
  classical
  let X := Ω × Marks H C × ℝ
  let W (T : X) := window P H T.1 T.2.2
  let S (T : X) (j : ℤ) := positionScore P H C T.2.1 T.1 j
  let R (T : X) := (W T).filter fun j => ∀ k ∈ W T, S T k = S T j → j ≤ k
  have hR : Measurable R := by
    apply measurable_finset_iff.mpr
    intro j
    simp only [R, Finset.mem_filter]
    refine ((measurable_finset_iff.mp window_measurable) j).and
      (Measurable.forall fun k : ℤ => ?_)
    exact ((measurable_finset_iff.mp window_measurable) k).imp
      (((positionScore_measurable k).eq (positionScore_measurable j)).imp measurable_const)
  have himage (T : X) : (R T).image (S T) = scoreLevels P H C T.2.1 T.1 T.2.2 := by
    ext r
    simp only [scoreLevels, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, (Finset.mem_filter.mp hj).1, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      let A := scoreGroup P H C T.2.1 T.1 T.2.2 (S T j)
      have hA : A.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
      obtain ⟨hk, he⟩ := Finset.mem_filter.mp (A.min'_mem hA)
      refine ⟨A.min' hA, Finset.mem_filter.mpr ⟨hk, ?_⟩, he⟩
      intro k hk' hs
      exact A.min'_le k (Finset.mem_filter.mpr ⟨hk', hs.trans he⟩)
  have hinj (T : X) : Set.InjOn (S T) (R T : Set ℤ) := by
    intro j hj k hk h
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp (show j ∈ R T from hj)
    obtain ⟨hk, hk'⟩ := Finset.mem_filter.mp (show k ∈ R T from hk)
    exact le_antisymm (hj' k hk h.symm) (hk' j hj h)
  simp_rw [← himage, Finset.sum_image (hinj _)]
  exact measurable_from_finset R hR
    (fun A T => ∑ j ∈ A, f (T, S T j))
    (fun A => Finset.measurable_sum _ fun j _ => hf.comp (measurable_id.prodMk
      (positionScore_measurable j)))

private def borelDrop {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    (g : ℤ → Finset ℤ → Ω → ℝ) (j : ℤ) (T : (Ω × Marks H C × ℝ) × ℝ) : ℝ :=
  let y := T.1.1
  let ξ := T.1.2.2
  let w := T.1.2.1
  let r := T.2
  g j ((window P H y ξ).filter fun k => r < positionScore P H C w y k) y -
    g j (revealedIndices P H C w y ξ r) y

private theorem borelDrop_measurable {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    {g : ℤ → Finset ℤ → Ω → ℝ} (hg : ∀ j A, Measurable (g j A)) (j : ℤ) :
    Measurable (borelDrop (P := P) (H := H) (C := C) g j) := by
  classical
  let X := Ω × Marks H C × ℝ
  let W (T : X × ℝ) := window P H T.1.1 T.1.2.2
  let S (T : X × ℝ) (k : ℤ) := positionScore P H C T.1.2.1 T.1.1 k
  have hW : Measurable W := window_measurable.comp measurable_fst
  have hS (k : ℤ) : Measurable (fun T => S T k) := (positionScore_measurable k).comp measurable_fst
  have hA : Measurable (fun T : X × ℝ => (W T).filter fun k => T.2 < S T k) :=
    measurable_finset_iff.mpr fun k => by
      simpa only [Finset.mem_filter] using
        (((measurable_finset_iff.mp hW) k).and (measurable_snd.lt (hS k)))
  have hB : Measurable (fun T : X × ℝ => (W T).filter fun k => T.2 ≤ S T k) :=
    measurable_finset_iff.mpr fun k => by
      simpa only [Finset.mem_filter] using
        (((measurable_finset_iff.mp hW) k).and (measurable_snd.le' (hS k)))
  exact (measurable_from_finset _ hA (fun A T => g j A T.1.1)
    (fun A => (hg j A).comp measurable_fst.fst)).sub
    (measurable_from_finset _ hB (fun A T => g j A T.1.1)
      (fun A => (hg j A).comp measurable_fst.fst))

private theorem groups_measurable {P : PrefixModel Ω} {H : ℕ} {C : ℝ} :
    Measurable (fun T : (Ω × Marks H C × ℝ) × ℝ => groupPrimes P H C T.1.2.1 T.1.1 T.1.2.2 T.2) := by
  classical
  let X := (Ω × Marks H C × ℝ) × ℝ
  let A (T : X) := scoreGroup P H C T.1.2.1 T.1.1 T.1.2.2 T.2
  have hA : Measurable A := measurable_finset_iff.mpr fun j => by
    simp only [A, scoreGroup, Finset.mem_filter]
    exact ((((measurable_finset_iff.mp window_measurable) j).comp measurable_fst).and
      (((positionScore_measurable j).comp measurable_fst).eq measurable_snd))
  refine measurable_from_finset A hA (fun B T =>
    if h : B.Nonempty then CodingVersionsSpec.positivePrimes P H C T.1.2.1 T.1.1 (B.min' h)
    else ∅) ?_
  intro B
  split
  next h =>
    refine measurable_finset_iff.mpr fun p => ?_
    simp only [CodingVersionsSpec.positivePrimes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (measurable_const.lt ((measurable_pi_apply p).comp measurable_fst.snd.fst)).and
      (measurableSet_setOfPred.mp ((measurable_hit p.val (B.min' h)).preimage
        (P.measurable_z.comp measurable_fst.fst)))
  next h => exact measurable_const

private def hitAtGroup {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    (b d : ℕ) (h : ℤ) (T : (Ω × Marks H C × ℝ) × ℝ) : ℝ := by
  classical
  exact if (groupPrimes P H C T.1.2.1 T.1.1 T.1.2.2 T.2 ∩
    hitPrimes H C b d (P.z T.1.1) h).Nonempty then 1 else 0

private theorem hitAtGroup_measurable {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    (b d : ℕ) (h : ℤ) :
    Measurable (hitAtGroup (P := P) (H := H) (C := C) b d h) := by
  classical
  unfold hitAtGroup
  refine measurable_const.ite ?_ measurable_const
  let T := (Ω × Marks H C × ℝ) × ℝ
  let I := Finset (PoolPrime H C)
  let g (X : T) : I := groupPrimes P H C X.1.2.1 X.1.1 X.1.2.2 X.2
  let f (X : T) : I := hitPrimes H C b d (P.z X.1.1) h
  have hg : Measurable g := groups_measurable
  have hf : Measurable f := (hits_measurable b d h).comp
    (P.measurable_z.comp measurable_fst.fst)
  have hm : Measurable (fun q : I × I => (q.1 ∩ q.2).Nonempty) := measurable_of_countable _
  exact (hm.comp (hg.prodMk hf)).setOf

open private unit_time measurable_increment shift_dilate from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter
open private joint_probability from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDispersion
open private origin_bounded adaptive_bounded posterior_le_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing

private abbrev Draw (Ω : Type*) (H : ℕ) (C : ℝ) := Ω × ℕ × Marks H C × ℝ

private def downWeight (P : PrefixModel Ω) {H : ℕ} {C D : ℝ} (b : ℕ+) (F : Finset ℤ)
    (X : Draw Ω H C) : ℝ :=
  let d := CodingPosteriorSpec.positiveScale X.2.1
  rowWeight H C D b.val d.val (P.z (upperSample P b d X.1)) F X.2.2.1

private theorem measurable_downWeight (P : PrefixModel Ω) {H : ℕ} {C D : ℝ}
    (b : ℕ+) (F : Finset ℤ) (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1) :
    Measurable (downWeight P (H := H) (C := C) (D := D) b F) := by
  let g (X : (Ω × Marks H C) × ℕ) :=
    let d := CodingPosteriorSpec.positiveScale X.2
    rowWeight H C D b.val d.val (P.z (upperSample P b d X.1.1)) F X.1.2
  have hg : Measurable g := by
    apply measurable_from_prod_countable_left
    intro k
    let d := CodingPosteriorSpec.positiveScale k
    obtain ⟨hm, _⟩ := row_bounded (C := C) hθ hθ₁ b.val d.val F
    have hz : Measurable (fun X : Ω × Marks H C => P.z (upperSample P b d X.1)) :=
      P.measurable_z.comp ((P.measurable_D (b * d)).comp measurable_fst)
    change Measurable (fun X : Ω × Marks H C =>
      rowWeight H C D b.val d.val (P.z (upperSample P b d X.1)) F X.2)
    have hzw : Measurable (fun X : Ω × Marks H C => (P.z (upperSample P b d X.1),X.2)) :=
      hz.prodMk measurable_snd
    change Measurable ((fun t : ProfiniteInt × Marks H C => rowWeight H C D b.val d.val t.1 F t.2) ∘
      (fun X : Ω × Marks H C => (P.z (upperSample P b d X.1),X.2)))
    exact Measurable.comp hm hzw
  let r (X : Draw Ω H C) : (Ω × Marks H C) × ℕ := ((X.1,X.2.2.1),X.2.1)
  change Measurable (g ∘ r)
  exact hg.comp (by unfold r; fun_prop)

private theorem ae_draw {P : PrefixModel Ω} {H : ℕ} {C D : ℝ}
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    {p : Ω → ℕ → Prop}
    (hp : ∀ d ∈ auxiliaryFactors H, ∀ᵐ x ∂P.M CodingRecenterSpec.unitCutoff, p x d) :
    ∀ᵐ X ∂sampleLaw P H C D, p X.1 X.2.1 := by
  letI := P.probability CodingRecenterSpec.unitCutoff
  letI := CodingRisk.offsetLaw_probability
  have ha : ∀ᵐ x ∂P.M CodingRecenterSpec.unitCutoff, ∀ d ∈ auxiliaryFactors H, p x d := by
    rw [ae_all_iff]
    intro d
    by_cases hd : d ∈ auxiliaryFactors H
    · simpa [hd] using hp d hd
    · simp [hd]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (aux_ae_mem H))] with X hX hd
  exact hX _ hd

private theorem ae_offset {P : PrefixModel Ω} {H : ℕ} {C D : ℝ}
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)] :
    ∀ᵐ X ∂sampleLaw P H C D, X.2.2.2 ∈ Ico (0 : ℝ) 1 := by
  letI := P.probability CodingRecenterSpec.unitCutoff
  letI := CodingRisk.offsetLaw_probability
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae CodingRisk.offsetLaw_ae_mem))

private theorem ae_unit_time (P : PrefixModel Ω) :
    ∀ᵐ x ∂P.M CodingRecenterSpec.unitCutoff, P.u x ∈ Ioc (0 : ℝ) 1 := by
  apply ae_of_ae_map P.measurable_u.aemeasurable
  rw [unit_time]
  exact ae_restrict_mem measurableSet_Ioc

private theorem window_small {P : PrefixModel Ω} {H : ℕ} {y : Ω} {ξ : ℝ}
    (hu : P.u y ∈ Ioc 0 (H : ℝ)) (hξ : ξ ∈ Ico 0 1) (j : ℤ)
    (hj : j ∈ window P H y ξ) : j ∈ Finset.Icc (-(H : ℤ)^2) ((H : ℤ)^2) := by
  obtain ⟨hl, hr⟩ := (CodingRisk.mem_window P H y ξ j).mp hj
  have h0 : 0 ≤ (H : ℝ) * P.u y := mul_nonneg (Nat.cast_nonneg _) hu.1.le
  have hL : (H : ℝ) * P.u y ≤ (H : ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg _)
  have hlow : -((H : ℝ)^2) ≤ (j : ℝ) := by
    have h := mul_le_of_le_one_right h0 hξ.2.le
    linarith
  have hhigh : (j : ℝ) ≤ (H : ℝ)^2 := by
    have h := mul_le_of_le_one_right h0 (show 1 - ξ ≤ 1 by linarith [hξ.1])
    exact hr.le.trans (h.trans hL)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩

private theorem upper_time {P : PrefixModel Ω} {H k : ℕ} {b : ℕ+}
    (hH : 1 ≤ H) (hd : k ∈ auxiliaryFactors H)
    (hbd : (b.val * k : ℝ) ≤ (H : ℝ) ^ (0.001 : ℝ)) {x : Ω}
    (hu : P.u x ∈ Ioc 0 1) :
    P.u (upperSample P b (CodingPosteriorSpec.positiveScale k) x) ∈ Ioc 0 (H : ℝ) := by
  rw [upperSample, scale_eq b hd, P.dilate_u,
    scale_val (show 0 < b.val * k from Nat.mul_pos b.property (auxiliaryFactor_pos hd)),
    Nat.cast_mul]
  have hp : 0 < (b.val : ℝ) * (k : ℝ) :=
    mul_pos (Nat.cast_pos.mpr b.property) (Nat.cast_pos.mpr (auxiliaryFactor_pos hd))
  exact ⟨mul_pos hp hu.1,
    (mul_le_of_le_one_right (by positivity) hu.2).trans
      (hbd.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hH) (by norm_num)))⟩

private theorem upper_preserving {P : PrefixModel Ω} {H : ℕ} {C D : ℝ} (b : ℕ+)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)] :
    let U (X : Draw Ω H C) :=
      ((upperSample P b (CodingPosteriorSpec.positiveScale X.2.1) X.1, X.2.1), X.2.2)
    MeasurePreserving U (sampleLaw P H C D)
      ((CodingPosteriorSpec.joint P.toPrefixData H b.val).prod ((marksLaw H C D).prod offsetLaw)) := by
  letI := P.probability CodingRecenterSpec.unitCutoff
  letI := CodingRisk.offsetLaw_probability
  let μ := (P.M CodingRecenterSpec.unitCutoff).prod (auxiliaryLaw H)
  let κ := (marksLaw H C D).prod offsetLaw
  let U₀ (X : Ω × ℕ) :=
    (upperSample P b (CodingPosteriorSpec.positiveScale X.2) X.1, X.2)
  let f := CodingPosteriorSpec.sample P.toPrefixData b.val
  have hf : MeasurePreserving f μ (CodingPosteriorSpec.joint P.toPrefixData H b.val) :=
    ⟨measurable_sample _ _, rfl⟩
  have hm : MeasurePreserving U₀ μ (CodingPosteriorSpec.joint P.toPrefixData H b.val) := by
    refine ⟨(measurable_upper P b).prodMk measurable_snd, ?_⟩
    rw [← hf.map_eq]
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (aux_ae_mem H)] with X hX
    simp only [U₀, f, upperSample, CodingPosteriorSpec.sample, scale_eq b hX]
  exact (hm.prod (MeasurePreserving.id κ)).comp
    (measurePreserving_prodAssoc (P.M CodingRecenterSpec.unitCutoff) (auxiliaryLaw H) κ).symm

private def chargeAt {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    (g : ℤ → Finset ℤ → Ω → ℝ) (b d : ℕ) (h : ℤ) (X : Ω × Marks H C × ℝ) : ℝ :=
  ∑ r ∈ scoreLevels P H C X.2.1 X.1 X.2.2,
    borelDrop (P := P) (H := H) (C := C) g 0 (X,r) *
    hitAtGroup (P := P) (H := H) (C := C) b d h (X,r)

private theorem chargeAt_measurable {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    {g : ℤ → Finset ℤ → Ω → ℝ} (hg : ∀ j A, Measurable (g j A))
    (b d : ℕ) (h : ℤ) :
    Measurable (chargeAt (P := P) (H := H) (C := C) g b d h) :=
  chain_sum_measurable (P := P) (H := H) (C := C)
    (fun T => borelDrop (P := P) (H := H) (C := C) g 0 T *
      hitAtGroup (P := P) (H := H) (C := C) b d h T)
    ((borelDrop_measurable (P := P) (H := H) (C := C) hg 0).mul
      (hitAtGroup_measurable (P := P) (H := H) (C := C) b d h))

private def charge {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    (g : ℤ → Finset ℤ → Ω → ℝ) (b : ℕ+) (h : ℤ) (X : Draw Ω H C) : ℝ :=
  let d := CodingPosteriorSpec.positiveScale X.2.1
  let y := upperSample P b d X.1
  chargeAt (P := P) (H := H) (C := C) g b.val d.val h (y,X.2.2)

private theorem charge_measurable {P : PrefixModel Ω} {H : ℕ} {C : ℝ}
    {g : ℤ → Finset ℤ → Ω → ℝ} (hg : ∀ j A, Measurable (g j A))
    (b : ℕ+) (h : ℤ) :
    Measurable (charge (P := P) (H := H) (C := C) g b h) := by
  let T := Ω × Marks H C × ℝ
  let f (X : T × ℕ) :=
    let d := CodingPosteriorSpec.positiveScale X.2
    chargeAt (P := P) (H := H) (C := C) g b.val d.val h (upperSample P b d X.1.1,X.1.2)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro k
    let d := CodingPosteriorSpec.positiveScale k
    have hm : Measurable (fun X : T => (upperSample P b d X.1, X.2)) :=
      ((P.measurable_D (b*d)).comp measurable_fst).prodMk measurable_snd
    exact (chargeAt_measurable (P := P) (H := H) (C := C) hg b.val d.val h).comp hm
  let R (X : Draw Ω H C) : T × ℕ := ((X.1,X.2.2),X.2.1)
  change Measurable (f ∘ R)
  exact hf.comp (by unfold R; fun_prop)

set_option maxHeartbeats 2500000 in
private theorem adaptive_upper_bound {P : PrefixModel Ω} (O : Observable P) {H : ℕ} {C D : ℝ} (b : ℕ+)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    (hb : AdmissibleMultiplier H C b.val) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hn : (auxiliaryFactors H).Nonempty) (F : Finset ℤ) (hF : 0 ∈ F) (h : ℤ)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    {g : ℤ → Finset ℤ → Ω → ℝ} (hg : ∀ j A, Measurable (g j A))
    (hborel : ∀ᵐ y ∂P.toPrefixData.reference, ∀ j A, g j A y = finiteRisk (P := P) O H j A y)
    (hH : 1 ≤ H)
    (hsize : ∀ d ∈ auxiliaryFactors H, (b.val * d : ℝ) ≤ (H : ℝ)^(0.001 : ℝ))
    (ε : ℝ)
    (hmix : (∫ T, originWeight H C D b.val (P.z T.1) T.2 *
        CodingMixingSpec.adaptiveMass P.toPrefixData H C D b.val F h T
        ∂CodingMixingSpec.law P.toPrefixData H C D b.val) ≤ ε) :
    (∫⁻ X : Draw Ω H C,
      {X | P.z (upperSample P b (CodingPosteriorSpec.positiveScale X.2.1) X.1) ∉
        largeHitEvent H C}.indicator
        (fun X => ENNReal.ofReal (downWeight P (H := H) (C := C) (D := D) b F X *
          charge (P := P) (H := H) (C := C) g b h X)) X ∂sampleLaw P H C D) ≤
      ENNReal.ofReal ε := by
  classical
  letI := CodingRisk.offsetLaw_probability
  let Q := P.toPrefixData
  let μ := CodingPosteriorSpec.sampleLaw Q H b.val
  let κ := (marksLaw H C D).prod offsetLaw
  let U (X : Draw Ω H C) :=
    ((upperSample P b (CodingPosteriorSpec.positiveScale X.2.1) X.1, X.2.1), X.2.2)
  let μ₁ := (CodingPosteriorSpec.joint Q H b.val).prod κ
  let a (T : Ω × Marks H C × ℝ) (r : ℝ) := borelDrop (P := P) (H := H) (C := C) g 0 (T,r)
  let c (d : ℕ) := chargeAt (P := P) (H := H) (C := C) g b.val d h
  let f (Y : (Ω × ℕ) × Marks H C × ℝ) :=
    if P.z Y.1.1 ∉ largeHitEvent H C then ENNReal.ofReal (
      rowWeight H C D b.val (CodingPosteriorSpec.positiveScale Y.1.2).val (P.z Y.1.1) F Y.2.1 *
      c (CodingPosteriorSpec.positiveScale Y.1.2).val (Y.1.1,Y.2)) else 0
  have hc (d : ℕ) : Measurable (c d) :=
    chargeAt_measurable (P := P) (H := H) (C := C) hg b.val d h
  have hf : Measurable f := by
    let f₀ (Y : (Ω × Marks H C × ℝ) × ℕ) :=
      f ((Y.1.1,Y.2),Y.1.2)
    have h₀ : Measurable f₀ := by
      apply measurable_from_prod_countable_left
      intro k
      let d := CodingPosteriorSpec.positiveScale k
      obtain ⟨hw, _⟩ := row_bounded (C := C) hθ hθ₁ b.val d.val F
      let v (T : Ω × Marks H C × ℝ) := rowWeight H C D b.val d.val (P.z T.1) F T.2.1
      let Z (T : Ω × Marks H C × ℝ) := (P.z T.1,T.2.1)
      have hZ : Measurable Z := (P.measurable_z.comp measurable_fst).prodMk measurable_snd.fst
      have hv : Measurable v := by
        change Measurable ((fun t : ProfiniteInt × Marks H C =>
          rowWeight H C D b.val d.val t.1 F t.2) ∘ Z)
        exact hw.comp hZ
      have hv' : Measurable (fun T : Ω × Marks H C × ℝ => ENNReal.ofReal (v T * c d.val T)) :=
        (hv.mul (hc d.val)).ennreal_ofReal
      change Measurable (fun T : Ω × Marks H C × ℝ =>
        if P.z T.1 ∉ largeHitEvent H C then ENNReal.ofReal (v T * c d.val T) else 0)
      exact hv'.ite
        ((measurable_largeHitEvent H C).compl.preimage (P.measurable_z.comp measurable_fst))
        measurable_const
    let reindex (Y : (Ω × ℕ) × Marks H C × ℝ) : (Ω × Marks H C × ℝ) × ℕ :=
      ((Y.1.1,Y.2),Y.1.2)
    have he : f = f₀ ∘ reindex := rfl
    rw [he]
    exact h₀.comp (by unfold reindex; fun_prop)
  have hU := upper_preserving (P := P) (H := H) (C := C) (D := D) b
  have hU' : MeasurePreserving U (sampleLaw P H C D) μ₁ := hU
  have hEq : (∫⁻ X, {X : Draw Ω H C | P.z (U X).1.1 ∉ largeHitEvent H C}.indicator
      (fun X => ENNReal.ofReal (downWeight P (H := H) (C := C) (D := D) b F X *
        c (CodingPosteriorSpec.positiveScale X.2.1).val ((U X).1.1,X.2.2))) X
      ∂sampleLaw P H C D) = ∫⁻ Y, f Y ∂μ₁ := by
    rw [← hU'.lintegral_comp hf]
    apply lintegral_congr
    intro X
    have hfX : f (U X) =
        if P.z (U X).1.1 ∉ largeHitEvent H C then ENNReal.ofReal
          (downWeight P (H := H) (C := C) (D := D) b F X *
            c (CodingPosteriorSpec.positiveScale X.2.1).val ((U X).1.1,X.2.2)) else 0 := rfl
    change _ = f (U X)
    rw [hfX]
    by_cases hX : P.z (U X).1.1 ∉ largeHitEvent H C <;> simp [hX]
  change (∫⁻ X, {X : Draw Ω H C | P.z (U X).1.1 ∉ largeHitEvent H C}.indicator
      (fun X => ENNReal.ofReal (downWeight P (H := H) (C := C) (D := D) b F X *
        c (CodingPosteriorSpec.positiveScale X.2.1).val ((U X).1.1,X.2.2))) X
      ∂sampleLaw P H C D) ≤ _
  rw [hEq, posterior_lintegral κ P (H := H) (b := b.val) (C := C) hb hdis hn hf]
  letI := sample_probability Q H b.val hn
  have hjoint : IsProbabilityMeasure (CodingPosteriorSpec.joint Q H b.val) :=
    joint_probability Q H b.val hn
  letI := hjoint
  have hmarg : MeasurePreserving (fun X => (U X).1.1) (sampleLaw P H C D) μ :=
    (⟨measurable_fst, rfl⟩ : MeasurePreserving Prod.fst
      (CodingPosteriorSpec.joint Q H b.val) μ).comp
      ((measurePreserving_fst (μ := CodingPosteriorSpec.joint Q H b.val) (ν := κ)).comp hU')
  have hac := CodingModel.prefix_absolutelyContinuous Q CodingRecenterSpec.unitCutoff
  have hμ : μ ≪ Q.reference := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hnull
    have ha : ∀ᵐ y ∂Q.reference, y ∉ A := by
      rwa [ae_iff, show {y | ¬ y ∉ A} = A by simp]
    have hd : ∀ᵐ X : Draw Ω H C ∂sampleLaw P H C D, (U X).1.1 ∉ A :=
      ae_draw (P := P) (H := H) (C := C) (D := D) (p := fun x d =>
        upperSample P b (CodingPosteriorSpec.positiveScale d) x ∉ A) fun d _ =>
          hac.ae_le ((CodingObservable.dilation_nonsingular P
            (b * CodingPosteriorSpec.positiveScale d)).ae ha)
    have hu := (ae_map_iff hmarg.measurable.aemeasurable hA.compl).2 hd
    rw [hmarg.map_eq, ae_iff] at hu
    simpa using hu
  have htime : ∀ᵐ y ∂μ, P.u y ∈ Ioc 0 (H : ℝ) := by
    rw [← hmarg.map_eq]
    apply (ae_map_iff hmarg.measurable.aemeasurable
      (P.measurable_u (measurableSet_Ioc : MeasurableSet (Ioc 0 (H : ℝ))))).2
    exact ae_draw (P := P) (H := H) (C := C) (D := D) (p := fun x d =>
      P.u (upperSample P b (CodingPosteriorSpec.positiveScale d) x) ∈ Ioc 0 (H : ℝ))
        fun d hd => (ae_unit_time P).mono fun x hx => upper_time hH hd (hsize d hd) hx
  have ht : ∀ᵐ y ∂μ, P.u y ∈ Ioc 0 (H : ℝ) ∧
        (∀ j A, g j A y = finiteRisk O H j A y) ∧
        (∀ w ξ, (∀ r, 0 ≤ riskDrop O H C w 0 y ξ r) ∧
          ∑ r ∈ scoreLevels P H C w y ξ, riskDrop O H C w 0 y ξ r ≤ 1) := by
    filter_upwards [htime, hμ.ae_le hborel, hμ.ae_le (CodingVersions.groupDrops O H)]
      with y hy hg' ha
    exact ⟨hy, hg', fun w ξ => ⟨fun r => (ha C w ξ).1 0 r, (ha C w ξ).2.1 0⟩⟩
  let bound (T : Ω × Marks H C) := originWeight H C D b.val (P.z T.1) T.2 *
    CodingMixingSpec.adaptiveMass Q H C D b.val F h T
  have hp := (CodingPosterior.posterior P H C b.val hb hdis hn).1
  have hbound : Bounded bound :=
    ((origin_bounded (C := C) b.val hθ hθ₁).comp ((P.measurable_z.comp measurable_fst).prodMk
      measurable_snd)).mul (adaptive_bounded (Q := Q) (H := H) (b := b.val) (C := C) (D := D) (F := F) hθ hθ₁ hp h)
  have hpos (T : Ω × Marks H C) : 0 ≤ bound T := mul_nonneg
    (average_bounds hθ hθ₁ T.2 (originPrimes H C b.val (P.z T.1))).1
    ((adaptive_bounds (Q := Q) (H := H) (b := b.val) (C := C) (D := D) (F := F) hθ hθ₁ h T).1.1)
  calc
    _ ≤ ∫⁻ T : Ω × Marks H C × ℝ, ENNReal.ofReal (bound (T.1,T.2.1)) ∂μ.prod κ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae CodingRisk.offsetLaw_ae_mem)]
        with T hT hξ
      let y := T.1
      let w := T.2.1
      let ξ := T.2.2
      by_cases hl : P.z y ∉ largeHitEvent H C
      · have hdrop (r : ℝ) : a T r = riskDrop O H C w 0 y ξ r := by
          simp [a, borelDrop, riskDrop, y, w, ξ, hT.2.1]
        have ha := hT.2.2 w ξ
        have hc₀ (d : ℕ) : 0 ≤ c d T := by
          unfold c chargeAt
          apply Finset.sum_nonneg
          intro r hr
          have ha₀ : 0 ≤ a T r := by rw [hdrop]; exact ha.1 r
          exact mul_nonneg ha₀ (by
            unfold hitAtGroup
            split <;> norm_num)
        have hcard (r : ℝ) : ((groupPrimes P H C w y ξ r).card : ℝ) ≤ logHeight H ^ 2 :=
          group_card (window_small hT.1 hξ) hl
        have hdom := mass_domination (P := P) (H := H) (b := b.val) (C := C) (D := D) F h hθ hθ₁ (y,w)
          (scoreLevels P H C w y ξ) (a T) (groupPrimes P H C w y ξ)
          (fun r _ => (hdrop r).symm ▸ ha.1 r) (by simp_rw [hdrop]; exact ha.2)
          (fun r _ => hcard r)
        have he (d : ℕ) (hd : d ∈ auxiliaryFactors H) :
            f ((y,d), T.2) = ENNReal.ofReal
              (rowWeight H C D b.val d (P.z y) F w * c d T) := by
          simp [f, hl, y, w, scale_val (auxiliaryFactor_pos hd)]
        have hf' (d : ℕ) (hd : d ∈ auxiliaryFactors H) :
            CodingPosteriorSpec.posterior Q H b.val y d * f ((y,d), T.2) =
              ENNReal.ofReal ((CodingPosteriorSpec.posterior Q H b.val y d).toReal *
                (rowWeight H C D b.val d (P.z y) F w * c d T)) := by
          rw [he d hd, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
              (posterior_le_one Q H b.val y d hd))]
        rw [Finset.sum_congr rfl hf', ← ENNReal.ofReal_sum_of_nonneg
          (fun d _ => mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg (row_nonneg hθ _ _ _ _ _) (hc₀ d)))]
        apply ENNReal.ofReal_le_ofReal
        change _ ≤ bound (y,w)
        calc
          _ = originWeight H C D b.val (P.z y) w *
              ∑ d ∈ auxiliaryFactors H, (CodingPosteriorSpec.posterior Q H b.val y d).toReal *
                offOriginWeight H C D b.val d (P.z y) F w * c d T := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d hd
            rw [CodingHits.rowWeightSplit H C D b.val d _ F _ hF]
            ring
          _ ≤ bound (y,w) :=
            mul_le_mul_of_nonneg_left hdom
              (average_bounds hθ hθ₁ w (originPrimes H C b.val (P.z y))).1
      · have he (d : ℕ) : f ((y,d), T.2) = 0 := by simp [f, y, hl]
        change (∑ d ∈ auxiliaryFactors H,
          CodingPosteriorSpec.posterior Q H b.val y d * f ((y,d),T.2)) ≤ _
        simp [he]
    _ = ENNReal.ofReal (∫ T, bound T ∂CodingMixingSpec.law Q H C D b.val) := by
      let hmp := measurePreserving_prodAssoc μ (marksLaw H C D) offsetLaw
      have hfst : MeasurePreserving (fun T : Ω × Marks H C × ℝ => (T.1,T.2.1))
          (μ.prod κ) (CodingMixingSpec.law Q H C D b.val) :=
        (measurePreserving_fst (μ := μ.prod (marksLaw H C D)) (ν := offsetLaw)).comp hmp.symm
      letI : IsProbabilityMeasure (CodingMixingSpec.law Q H C D b.val) :=
        inferInstanceAs (IsProbabilityMeasure (μ.prod (marksLaw H C D)))
      have hi := hbound.integrable (CodingMixingSpec.law Q H C D b.val)
      obtain ⟨hm, _⟩ := hbound
      rw [hfst.lintegral_comp hm.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmix

private def advance (P : PrefixModel Ω) {H : ℕ} {C : ℝ} (i : ℕ) (X : Draw Ω H C) :
    Draw Ω H C :=
  (CodingObservableSpec.shift P (i : ℤ) X.1, X.2.1, X.2.2.1,
    Int.fract (X.2.2.2 + CodingRecenterSpec.offsetIncrement P H i X.1))

private theorem advance_preserving {P : PrefixModel Ω} {H : ℕ} {C D : ℝ} (i : ℕ)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)] :
    MeasurePreserving (advance P (H := H) (C := C) i) (sampleLaw P H C D)
      (sampleLaw P H C D) := by
  letI := CodingRisk.offsetLaw_probability
  letI := P.probability CodingRecenterSpec.unitCutoff
  let ν := auxiliaryLaw H
  let κ := marksLaw H C D
  let E := MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ω)
    (MeasurableEquiv.prodAssoc : (ℕ × Marks H C) × ℝ ≃ᵐ ℕ × Marks H C × ℝ)
  have hA : MeasurePreserving E ((P.M CodingRecenterSpec.unitCutoff).prod ((ν.prod κ).prod offsetLaw))
      (sampleLaw P H C D) :=
    (MeasurePreserving.id (P.M CodingRecenterSpec.unitCutoff)).prod
      (measurePreserving_prodAssoc ν κ offsetLaw)
  have h := CodingRecenter.jointLaw P (ν.prod κ) H i
  exact hA.comp (h.comp hA.symm)

private theorem weight_wrap {P : PrefixModel Ω} {H n i : ℕ} {C D : ℝ}
    (b : ℕ+) [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    (hH : 0 < H) (hi : i < n) (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (hm : ∀ᵐ d ∂auxiliaryLaw H, ∀ z : ProfiniteInt,
      (∫ w, rowWeight H C D b.val (CodingPosteriorSpec.positiveScale d).val z
        (offsets n) w ∂marksLaw H C D) = 1) :
    (∫⁻ X, {X : Draw Ω H C | CodingRecenterSpec.wrap P H i X.1 X.2.2.2}.indicator
      (fun X => ENNReal.ofReal (downWeight P (H := H) (C := C) (D := D) b (offsets n) X)) X
      ∂sampleLaw P H C D) ≤ CodingRecenterSpec.wrapBound H n := by
  letI := CodingRisk.offsetLaw_probability
  let W (X : Ω × ℕ) (w : Marks H C) :=
    ENNReal.ofReal (downWeight P (H := H) (C := C) (D := D) b (offsets n) (X.1,X.2,w,0))
  have hW : Measurable (fun X : (Ω × ℕ) × Marks H C => W X.1 X.2) :=
    (measurable_downWeight P (H := H) (C := C) (D := D) b (offsets n) hθ hθ₁).ennreal_ofReal.comp (by fun_prop)
  have hmean : ∀ᵐ X ∂(P.M CodingRecenterSpec.unitCutoff).prod (auxiliaryLaw H),
      (∫⁻ w, W X w ∂marksLaw H C D) = 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hm] with X hX
    let d := CodingPosteriorSpec.positiveScale X.2
    let y := upperSample P b d X.1
    let f := rowWeight H C D b.val d.val (P.z y) (offsets n)
    have hf : Integrable f (marksLaw H C D) :=
      ((row_bounded hθ hθ₁ b.val d.val (offsets n)).comp
        (measurable_const.prodMk measurable_id)).integrable _
    change (∫⁻ w, ENNReal.ofReal (f w) ∂marksLaw H C D) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ (row_nonneg hθ _ _ _ _)), hX]
    simp
  have hh := CodingRecenter.weightedWrapProbability P (auxiliaryLaw H) (marksLaw H C D)
    H n i W hH hi hW hmean
  have hme := measurePreserving_prodAssoc (P.M CodingRecenterSpec.unitCutoff)
    (auxiliaryLaw H) ((marksLaw H C D).prod offsetLaw)
  have hE : MeasurableSet {X : Draw Ω H C | CodingRecenterSpec.wrap P H i X.1 X.2.2.2} :=
    measurableSet_le measurable_const (measurable_snd.snd.snd.add
      ((measurable_increment P H i).comp measurable_fst))
  have hf := (measurable_downWeight P (H := H) (C := C) (D := D) b (offsets n) hθ hθ₁).ennreal_ofReal.indicator hE
  exact (hme.lintegral_comp hf).symm.le.trans hh

set_option maxHeartbeats 2500000 in
private theorem collision_bounded_integrable {P : PrefixModel Ω} {O : Observable P} {η : ℝ}
    (s : Seed O η) (i i' : Fin s.n) {H : ℕ} {C D : ℝ} (b : ℕ+)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1) :
    let f := collisionIntegrand s H C D b i i'
    Integrable f (sampleLaw P H C D) ∧
      ∀ᵐ X ∂sampleLaw P H C D, 0 ≤ f X ∧
        f X ≤ s.M₀ * downWeight P (H := H) (C := C) (D := D) b (offsets s.n) X := by
  classical
  letI := P.probability CodingRecenterSpec.unitCutoff
  letI := CodingRisk.offsetLaw_probability
  letI : IsProbabilityMeasure (sampleLaw P H C D) :=
    inferInstanceAs (IsProbabilityMeasure
      ((P.M CodingRecenterSpec.unitCutoff).prod ((auxiliaryLaw H).prod
        ((marksLaw H C D).prod offsetLaw))))
  obtain ⟨g, hg, hge⟩ := finiteRisk_borel O H
  let W := downWeight P (H := H) (C := C) (D := D) b (offsets s.n)
  let ρ := lowerWeight P s.π₀ s.wIn i
  let S (d : ℕ+) (T : Ω × Marks H C × ℝ) :=
    ∑ r ∈ scoreLevels P H C T.2.1 T.1 T.2.2,
      borelDrop (P := P) (H := H) (C := C) g ((i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ)) (T,r) *
        hitAtGroup (P := P) (H := H) (C := C) b.val d.val i.val (T,r) *
        hitAtGroup (P := P) (H := H) (C := C) b.val d.val i'.val (T,r)
  have hρ : Measurable ρ := (CodingWeight.measurable_weight s.π₀ s.wIn).comp
    (P.measurable_z.add_const _)
  have hS (d : ℕ+) : Measurable (S d) := by
    let T := (Ω × Marks H C × ℝ) × ℝ
    let v (X : T) :=
      borelDrop (P := P) (H := H) (C := C) g ((i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ)) X *
        hitAtGroup (P := P) (H := H) (C := C) b.val d.val i.val X *
        hitAtGroup (P := P) (H := H) (C := C) b.val d.val i'.val X
    have hv : Measurable v :=
      ((borelDrop_measurable (P := P) (H := H) (C := C) hg _).mul
        (hitAtGroup_measurable (P := P) (H := H) (C := C) b.val d.val i.val)).mul
          (hitAtGroup_measurable (P := P) (H := H) (C := C) b.val d.val i'.val)
    exact chain_sum_measurable (P := P) (H := H) (C := C) v hv
  let E (X : Draw Ω H C) :=
    let d := CodingPosteriorSpec.positiveScale X.2.1
    S d (upperSample P b d X.1,X.2.2)
  have hE : Measurable E := by
    let f (X : (Ω × Marks H C × ℝ) × ℕ) :=
      let d := CodingPosteriorSpec.positiveScale X.2
      S d (upperSample P b d X.1.1,X.1.2)
    have hf : Measurable f := by
      apply measurable_from_prod_countable_left
      intro k
      let d := CodingPosteriorSpec.positiveScale k
      let U (T : Ω × Marks H C × ℝ) := (upperSample P b d T.1,T.2)
      have hU : Measurable U :=
        ((P.measurable_D (b*d)).comp measurable_fst).prodMk measurable_snd
      change Measurable (S d ∘ U)
      exact (hS d).comp hU
    let R (X : Draw Ω H C) : (Ω × Marks H C × ℝ) × ℕ := ((X.1,X.2.2),X.2.1)
    change Measurable (f ∘ R)
    exact hf.comp (by unfold R; fun_prop)
  let f := collisionIntegrand s H C D b i i'
  have heq : f =ᵐ[sampleLaw P H C D] fun X => W X * ρ X.1 * E X := by
    have hdil (d : ℕ) : ∀ᵐ x ∂P.M CodingRecenterSpec.unitCutoff,
        ∀ j A, g j A (upperSample P b (CodingPosteriorSpec.positiveScale d) x) =
          finiteRisk O H j A (upperSample P b (CodingPosteriorSpec.positiveScale d) x) :=
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData CodingRecenterSpec.unitCutoff).ae_le
        ((CodingObservable.dilation_nonsingular P _).ae hge)
    filter_upwards [ae_draw (P := P) (H := H) (C := C) (D := D) (fun d _ => hdil d)] with X hX
    simp only [f, collisionIntegrand, W, downWeight, selectionWeight, E, S, ρ,
      targetDrop, hitAtGroup, hitIndicator, HitsGroup, borelDrop, riskDrop, hX]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs <;> rfl
  have hbounds : ∀ᵐ X ∂sampleLaw P H C D, 0 ≤ f X ∧ f X ≤ s.M₀ * W X := by
    have ha (d : ℕ) := (CodingModel.prefix_absolutelyContinuous P.toPrefixData
        CodingRecenterSpec.unitCutoff).ae_le
      ((CodingObservable.dilation_nonsingular P (b * CodingPosteriorSpec.positiveScale d)).ae
        (CodingVersions.groupDrops O H))
    filter_upwards [ae_draw (P := P) (H := H) (C := C) (D := D) (fun d _ => ha d)] with X hX
    let d := CodingPosteriorSpec.positiveScale X.2.1
    let w := X.2.2.1
    let y := upperSample P b d X.1
    let ξ := X.2.2.2
    let a := targetDrop O H C w b d i y ξ
    let u := hitIndicator P H C w b d i y ξ
    let v := hitIndicator P H C w b d i' y ξ
    let L := scoreLevels P H C w y ξ
    have ha₀ (r : ℝ) : 0 ≤ a r := (hX C w ξ).1 _ r
    have ha₁ : ∑ r ∈ L, a r ≤ 1 := (hX C w ξ).2.1 _
    have htest (k : Fin s.n) (r : ℝ) : hitIndicator P H C w b d k y ξ r ∈ Icc (0 : ℝ) 1 := by
      unfold hitIndicator
      split <;> norm_num
    have h₀ : 0 ≤ ∑ r ∈ L, a r * u r * v r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (ha₀ r) (htest i r).1) (htest i' r).1
    have h₁ : ∑ r ∈ L, a r * u r * v r ≤ 1 := le_trans
      (Finset.sum_le_sum fun r _ => (mul_le_of_le_one_right
        (mul_nonneg (ha₀ r) (htest i r).1) (htest i' r).2).trans
          (mul_le_of_le_one_right (ha₀ r) (htest i r).2)) ha₁
    have hw : 0 ≤ W X := row_nonneg hθ _ _ _ _ _
    have hρ := s.weight_bounds (P.z X.1 + (i.val : ProfiniteInt))
    exact ⟨mul_nonneg (mul_nonneg hw hρ.1) h₀,
      (mul_le_of_le_one_right (mul_nonneg hw hρ.1) h₁).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hρ.2 hw)⟩
  refine ⟨Integrable.of_bound
    ((((measurable_downWeight P (H := H) (C := C) (D := D) b (offsets s.n) hθ hθ₁).mul (hρ.comp measurable_fst)).mul
      hE).aestronglyMeasurable.congr heq.symm) (s.M₀ * (markProbability H D)⁻¹ ^ (offsets s.n).card)
    ?_, hbounds⟩
  filter_upwards [hbounds] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg hX.1]
  refine hX.2.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans s.M₀_ge_one))
  unfold W downWeight rowWeight
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀
    (fun h _ => (average_bounds hθ hθ₁ X.2.2.1 _).1)
    (fun h _ => (average_bounds hθ hθ₁ X.2.2.1 _).2)

private theorem advance_residue {P : PrefixModel Ω} (b d : ℕ+) (i : ℕ) (x : Ω) :
    P.z (upperSample P b d (CodingObservableSpec.shift P (i : ℤ) x)) =
      P.z (upperSample P b d x) +
        (((i : ℤ) * (b.val : ℤ) * (d.val : ℤ) : ℤ) : ProfiniteInt) := by
  let k := i * (b * d).val
  have hk : (k : ℤ) = (i : ℤ) * ((b * d).val : ℤ) := by push_cast; rfl
  change P.z (P.D (b * d) (CodingObservableSpec.shift P (i : ℤ) x)) =
    P.z (P.D (b * d) x) + _
  rw [← shift_dilate P (b * d) i x, ← hk, z_shift_nat]
  simp [k, mul_assoc]

set_option maxHeartbeats 2500000 in
private theorem recenter_charge {P : PrefixModel Ω} {O : Observable P} {η : ℝ}
    (s : Seed O η) (i i' : Fin s.n) {H : ℕ} {C D : ℝ} (b : ℕ+)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    (hH : 0 < H) (hθ : 0 < markProbability H D)
    {g : ℤ → Finset ℤ → Ω → ℝ}
    (hge : ∀ᵐ y ∂P.toPrefixData.reference, ∀ j A, g j A y = finiteRisk O H j A y) :
    let F := translatedOffsets s.n i.val
    let h := (i'.val : ℤ) - i.val
    ∀ᵐ X ∂sampleLaw P H C D, ¬ CodingRecenterSpec.wrap P H i.val X.1 X.2.2.2 →
      collisionIntegrand s H C D b i i' X ≤ s.M₀ *
        (downWeight P (H := H) (C := C) (D := D) b F (advance P i.val X) *
          charge (P := P) (H := H) (C := C) g b h (advance P i.val X)) := by
  classical
  let F := translatedOffsets s.n i.val
  let h := (i'.val : ℤ) - i.val
  have he (d : ℕ) := (CodingModel.prefix_absolutelyContinuous P.toPrefixData
        CodingRecenterSpec.unitCutoff).ae_le
      ((CodingObservable.dilation_nonsingular P (b * CodingPosteriorSpec.positiveScale d)).ae hge)
  have ha (d : ℕ) := (CodingModel.prefix_absolutelyContinuous P.toPrefixData
        CodingRecenterSpec.unitCutoff).ae_le
      ((CodingObservable.dilation_nonsingular P (b * CodingPosteriorSpec.positiveScale d)).ae
        (CodingVersions.groupDrops O H))
  have hr (d : ℕ) := CodingRecenter.recenteredRisk O H
    (b * CodingPosteriorSpec.positiveScale d) i.val hH
  have hshift := advance_preserving (P := P) (H := H) (C := C) (D := D) i.val
  dsimp only
  filter_upwards [ae_draw (P := P) (H := H) (C := C) (D := D) (fun d _ => hr d), ae_draw (P := P) (H := H) (C := C) (D := D) (fun d _ => ha d),
    ae_draw (P := P) (H := H) (C := C) (D := D) (fun _ _ => ae_unit_time P), ae_offset (P := P) (H := H) (C := C) (D := D),
    hshift.quasiMeasurePreserving.ae (ae_draw (P := P) (H := H) (C := C) (D := D) (fun d _ => he d))] with X hr ha hu hξ hg hw
  let d := CodingPosteriorSpec.positiveScale X.2.1
  let Y := advance P (H := H) (C := C) i.val X
  let y := upperSample P b d X.1
  let y' := upperSample P b d Y.1
  let w := X.2.2.1
  let ξ := X.2.2.2
  let ξ' := Y.2.2.2
  let a := b * d
  have hequiv := CodingRecenter.windowTranslation P H C a i.val w X.1 ξ hH hu.1 hξ hw
  have ht : CodingObservableSpec.shift P ((i.val : ℤ) * (a.val : ℤ)) y = y' := hequiv.1
  have hlevels : scoreLevels P H C w y' ξ' = scoreLevels P H C w y ξ := by
    have he := hequiv.2.2.2.2.2.1
    change orderedScores P H C w (CodingObservableSpec.shift P _ y) ξ' =
      orderedScores P H C w y ξ at he
    rw [ht] at he
    simpa [orderedScores] using congrArg List.toFinset he
  have hgroup (r : ℝ) : groupPrimes P H C w y' ξ' r = groupPrimes P H C w y ξ r := by
    have he := hequiv.2.2.2.2.2.2 r
    change groupPrimes P H C w (CodingObservableSpec.shift P _ y) ξ' r = _ at he
    rwa [ht] at he
  have hz := advance_residue (P := P) b d i.val X.1
  change P.z y' = _ at hz
  change ∀ j A, g j A y' = finiteRisk O H j A y' at hg
  have hdrop (r : ℝ) : targetDrop O H C w b d i y ξ r =
      borelDrop (P := P) (H := H) (C := C) g 0 ((y',w,ξ'), r) := by
    have hr' := (hr C w ξ hξ hw r).2
    change riskDrop O H C w ((i.val : ℤ) * (a.val : ℤ)) y ξ r =
      riskDrop O H C w 0 (CodingObservableSpec.shift P _ y) ξ' r at hr'
    rw [ht] at hr'
    simpa [borelDrop, riskDrop, targetDrop, a, mul_assoc, hg] using hr'
  have hhit (r : ℝ) : hitAtGroup (P := P) (H := H) (C := C) b.val d.val h ((y',w,ξ'),r) =
      hitIndicator P H C w b d i' y ξ r := by
    unfold hitAtGroup hitIndicator HitsGroup
    dsimp only
    rw [hgroup, hz, hit_translate]
    simp [h, y]
  have hW : downWeight P (H := H) (C := C) (D := D) b F Y =
      selectionWeight P H C D w b d s.n y := by
    change rowWeight H C D b.val d.val (P.z y') F w = _
    rw [hz]
    exact row_translate b d (P.z y) s.n i.val w
  let E := ∑ r ∈ scoreLevels P H C w y ξ, targetDrop O H C w b d i y ξ r *
    hitIndicator P H C w b d i' y ξ r
  have hE : charge (P := P) (H := H) (C := C) g b h Y = E := by
    change (∑ r ∈ scoreLevels P H C w y' ξ',
      borelDrop (P := P) (H := H) (C := C) g 0 ((y',w,ξ'),r) *
        hitAtGroup (P := P) (H := H) (C := C) b.val d.val h ((y',w,ξ'),r)) = E
    simp only [hlevels, E, hhit, ← hdrop]
  have htgt (k : Fin s.n) (r : ℝ) : hitIndicator P H C w b d k y ξ r ∈ Icc (0 : ℝ) 1 := by
    unfold hitIndicator
    split <;> norm_num
  have hd0 (r : ℝ) : 0 ≤ targetDrop O H C w b d i y ξ r := (ha C w ξ).1 _ r
  have he0 : 0 ≤ E := Finset.sum_nonneg fun r _ => mul_nonneg (hd0 r) (htgt i' r).1
  have hle : (∑ r ∈ scoreLevels P H C w y ξ, targetDrop O H C w b d i y ξ r *
      hitIndicator P H C w b d i y ξ r * hitIndicator P H C w b d i' y ξ r) ≤ E :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hd0 r) (htgt i r).2) (htgt i' r).1
  have hw0 : 0 ≤ selectionWeight P H C D w b d s.n y := row_nonneg hθ _ _ _ _ _
  have hρ := s.weight_bounds (P.z X.1 + (i.val : ProfiniteInt))
  change _ ≤ s.M₀ * (downWeight P (H := H) (C := C) (D := D) b F Y *
    charge (P := P) (H := H) (C := C) g b h Y)
  rw [hE,hW]
  calc
    _ ≤ (selectionWeight P H C D w b d s.n y * lowerWeight P s.π₀ s.wIn i X.1) * E :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg hw0 hρ.1)
    _ = lowerWeight P s.π₀ s.wIn i X.1 * (selectionWeight P H C D w b d s.n y * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hρ.2 (mul_nonneg hw0 he0)

set_option maxHeartbeats 2500000 in
theorem collision : collisionStatement := by
  classical
  intro Ω mΩ P O η s i i' hii C D hD hCD ε hε
  let F := translatedOffsets s.n i.val
  let h := (i'.val : ℤ) - i.val
  let δ := ε / (3 * s.M₀)
  have hM : 0 < s.M₀ := zero_lt_one.trans_le s.M₀_ge_one
  have hδ : 0 < δ := div_pos hε (by positivity)
  have h0 : 0 ∈ F := mem_translatedOffsets.mpr (mem_offsets.mpr (by simp))
  have hh : h ∈ F.erase 0 := Finset.mem_erase.mpr ⟨by
    dsimp [h]
    intro he
    apply hii
    exact Fin.ext (by omega), mem_translatedOffsets.mpr (mem_offsets.mpr (by dsimp [h]; omega))⟩
  have hi0 : 0 ∈ offsets s.n := mem_offsets.mpr ⟨le_rfl, by exact_mod_cast s.n_pos⟩
  obtain ⟨K, hK, htail⟩ := largeHitBound C D hD hCD s.n
  have hsmall := (tail_tendsto K).eventually_le_const hδ
  have hwrap := (CodingRecenter.wrapLimit s.n).eventually_le_const
    (show (0 : ℝ≥0∞) < ENNReal.ofReal δ from ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), logHeight_atTop.eventually_gt_atTop 1,
    CodingBins.validDraws C D hD hCD, CodingBins.separatedPrimes C D hD hCD ∅,
    CodingBins.multiplierSizes C D hD hCD, htail, hsmall, hwrap,
    CodingOverlap.unbiasedWeights (offsets s.n) hi0 C D hD hCD,
    CodingOverlap.unbiasedWeights F h0 C D hD hCD,
    CodingMixing.adaptiveMixing F h0 h hh C D hD hCD δ hδ]
      with H hH hL hv hsep hsize htail hsmall hwrap hn₁ hn₂ hmix
  intro b hb
  have hH' : 0 < H := Nat.succ_le_iff.mp hH
  letI := hv.2.2.2.2.2.1
  letI := CodingRisk.offsetLaw_probability
  letI := P.probability CodingRecenterSpec.unitCutoff
  obtain ⟨hθ,hθ₁⟩ := markProbability_bounds hL (show 0 ≤ D by linarith)
  letI := marks_probability (C := C) hθ hθ₁
  let μ := sampleLaw P H C D
  let T := Draw Ω H C
  have hnorm (A : Finset ℤ)
      (hs : ∀ d ∈ auxiliaryFactors H, ∀ z : ProfiniteInt,
        (∫ w, rowWeight H C D b.val d z A w ∂marksLaw H C D) = 1) :
      ∀ᵐ d ∂auxiliaryLaw H, ∀ z : ProfiniteInt,
      (∫ w, rowWeight H C D b.val (CodingPosteriorSpec.positiveScale d).val z
        A w ∂marksLaw H C D) = 1 := by
    filter_upwards [aux_ae_mem H] with d hd z
    simpa [scale_val (auxiliaryFactor_pos hd)] using hs d hd z
  have hn₁' := hnorm (offsets s.n) fun d hd z => (hn₁ b.val d hb hd z).2
  have hn₂' := hnorm F fun d hd z => (hn₂ b.val d hb hd z).2
  obtain ⟨g, hg, hge⟩ := finiteRisk_borel O H
  let go : T → T := advance P i.val
  have hgo : MeasurePreserving go μ μ := advance_preserving (P := P) (H := H) (C := C) (D := D) i.val
  let f := collisionIntegrand s H C D b i i'
  let W := downWeight P (H := H) (C := C) (D := D) b (offsets s.n)
  let W' := downWeight P (H := H) (C := C) (D := D) b F
  let A : Set (Ω × ℕ) := {X | P.z (upperSample P b (CodingPosteriorSpec.positiveScale X.2)
    X.1) ∈ largeHitEvent H C}
  let E : Set T := {X | (X.1,X.2.1) ∈ A}
  let R : Set T := {X | CodingRecenterSpec.wrap P H i.val X.1 X.2.2.2}
  let r : T → ℝ≥0∞ := R.indicator (fun X => ENNReal.ofReal (W X))
  let t : T → ℝ≥0∞ := E.indicator (fun X => ENNReal.ofReal (W' X))
  let q : T → ℝ≥0∞ := Eᶜ.indicator (fun X =>
    ENNReal.ofReal (W' X * charge (P := P) (H := H) (C := C) g b h X))
  have hA : MeasurableSet A := (measurable_largeHitEvent H C).preimage
    (P.measurable_z.comp (measurable_upper P b))
  have hE : MeasurableSet E := hA.preimage (measurable_fst.prodMk measurable_snd.fst)
  have hR : MeasurableSet R :=
    measurableSet_le measurable_const (measurable_snd.snd.snd.add
      ((measurable_increment P H i.val).comp measurable_fst))
  have hmW' : Measurable W' := measurable_downWeight P (H := H) (C := C) (D := D) b F hθ hθ₁
  have hmW : Measurable W := measurable_downWeight P (H := H) (C := C) (D := D) b (offsets s.n) hθ hθ₁
  have hmr : Measurable r := hmW.ennreal_ofReal.indicator hR
  have hmt : Measurable t := hmW'.ennreal_ofReal.indicator hE
  have hmq : Measurable q :=
    (hmW'.mul (charge_measurable hg b h)).ennreal_ofReal.indicator hE.compl
  have ht : (∫⁻ X, t X ∂μ) ≤ ENNReal.ofReal δ := by
    have ht' := weighted_event P b F (auxiliaryLaw H) hθ hθ₁ hn₂' A hA
    change (∫⁻ X, t X ∂μ) = μ E at ht'
    rw [ht']
    exact ((htail P b hb).1).trans (ENNReal.ofReal_le_ofReal hsmall)
  have hr : (∫⁻ X, r X ∂μ) ≤ ENNReal.ofReal δ :=
    (weight_wrap (P := P) (H := H) (C := C) (D := D) b hH' i.isLt hθ hθ₁ hn₁').trans hwrap
  have hq : (∫⁻ X, q X ∂μ) ≤ ENNReal.ofReal δ :=
    adaptive_upper_bound O (H := H) (C := C) (D := D) b hb hsep.1 hv.2.2.1 F h0 h hθ hθ₁ hg hge hH
      (hsize.2.2 b.val hb) δ (hmix P b.val hb)
  have heqW (X : T) : W' (go X) = W X := by
    let d := CodingPosteriorSpec.positiveScale X.2.1
    change rowWeight H C D b.val d.val
      (P.z (upperSample P b d (CodingObservableSpec.shift P i.val X.1))) F X.2.2.1 = _
    rw [advance_residue]
    exact row_translate b d _ s.n i.val X.2.2.1
  obtain ⟨hf, hfb⟩ := collision_bounded_integrable s i i' (H := H) (C := C) (D := D) b hθ hθ₁
  have hcomp := recenter_charge s i i' (H := H) (C := C) (D := D) b hH' hθ hge
  have hle : (fun X => ENNReal.ofReal (f X)) ≤ᵐ[μ]
      (fun X => ENNReal.ofReal s.M₀ * (r X + t (go X) + q (go X))) := by
    filter_upwards [hfb, hcomp] with X hX hX'
    change 0 ≤ f X ∧ f X ≤ s.M₀ * W X at hX
    by_cases h₁ : X ∈ R
    · have hf' := ENNReal.ofReal_le_ofReal hX.2
      rw [ENNReal.ofReal_mul hM.le] at hf'
      exact hf'.trans (mul_le_mul' le_rfl
        (by unfold r; rw [Set.indicator_of_mem h₁]; exact (le_self_add).trans le_self_add))
    · by_cases h₂ : go X ∈ E
      · have hf' := ENNReal.ofReal_le_ofReal hX.2
        rw [ENNReal.ofReal_mul hM.le, ← heqW X] at hf'
        exact hf'.trans (mul_le_mul' le_rfl
          (by unfold t; rw [Set.indicator_of_mem h₂]; exact (le_add_self).trans le_self_add))
      · have hf' := ENNReal.ofReal_le_ofReal (hX' h₁)
        rw [ENNReal.ofReal_mul hM.le] at hf'
        exact hf'.trans (mul_le_mul' le_rfl
          (by unfold q; rw [Set.indicator_of_mem (Set.mem_compl h₂)]; exact le_add_self))
  have hfb₀ : ∀ᵐ X ∂μ, 0 ≤ f X := hfb.mono fun X hX => hX.1
  have hnonneg := integral_nonneg_of_ae hfb₀
  change |∫ X, f X ∂μ| ≤ ε
  rw [abs_of_nonneg hnonneg]
  have hupper :=
    calc
      ENNReal.ofReal (∫ X, f X ∂μ) = ∫⁻ X, ENNReal.ofReal (f X) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hf hfb₀
      _ ≤ ∫⁻ X, ENNReal.ofReal s.M₀ * (r X + t (go X) + q (go X)) ∂μ := lintegral_mono_ae hle
      _ = ENNReal.ofReal s.M₀ * ((∫⁻ X, r X ∂μ) + (∫⁻ X, t X ∂μ) + (∫⁻ X, q X ∂μ)) := by
        have hT := hmt.comp hgo.measurable
        have hQ := hmq.comp hgo.measurable
        have hsum : Measurable (fun X => r X + t (go X) + q (go X)) :=
          (hmr.add hT).add hQ
        have hrs : Measurable (fun X => r X + t (go X)) := hmr.add hT
        rw [lintegral_const_mul _ hsum, lintegral_add_left hrs (fun X => q (go X)),
          lintegral_add_left hmr (fun X => t (go X)), hgo.lintegral_comp hmt, hgo.lintegral_comp hmq]
      _ ≤ ENNReal.ofReal s.M₀ * (ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ) :=
        mul_le_mul' le_rfl (add_le_add (add_le_add hr ht) hq)
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le,
          ← ENNReal.ofReal_mul hM.le]
        congr 1
        dsimp [δ]
        field_simp [hM.ne']
        ring
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hupper

end

end OrdinaryV89.CodingCollisions
