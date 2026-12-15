import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMixing
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDispersion
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingMixing

open CodingModelSpec CodingDrawsSpec CodingHitsSpec CodingOverlapSpec
open CodingPosteriorSpec CodingDispersionSpec CodingMixingSpec
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
open Classical

open private logHeight_atTop logLogHeight_atTop pool_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private markProbability_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
open private joint_probability measurable_good extendCoordinates measurable_extendCoordinates
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDispersion
open private coordinates coordinates_law measurable_coordinates admissible_pos scale_val
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior

private structure Bounded {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K

namespace Bounded

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {f g : α → ℝ}

lemma of_interval {a b : ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Icc a b) : Bounded f :=
  ⟨hf, ⟨max (-a) b, fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact (neg_le_neg (le_max_left (-a) b)).trans (by simpa using (h x).1)
    · exact (h x).2.trans (le_max_right _ _)⟩⟩

lemma integrable (hf : Bounded f) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨K, hK⟩ := hf.bound
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable K (ae_of_all _ hK)

lemma comp (hf : Bounded f) {g : β → α} (hg : Measurable g) : Bounded (f ∘ g) :=
  ⟨hf.measurable.comp hg, hf.bound.imp fun _ h x => h (g x)⟩

lemma const (c : ℝ) : Bounded (fun _ : α => c) :=
  ⟨measurable_const, ⟨‖c‖, fun _ => le_rfl⟩⟩

lemma add (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x + g x) := by
  obtain ⟨A, hA⟩ := hf.bound
  obtain ⟨B, hB⟩ := hg.bound
  exact ⟨hf.measurable.add hg.measurable, ⟨A + B, fun x =>
    (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩⟩

lemma mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x * g x) := by
  obtain ⟨A, hA⟩ := hf.bound
  obtain ⟨B, hB⟩ := hg.bound
  exact ⟨hf.measurable.mul hg.measurable, ⟨A * B, fun x => by
    rw [norm_mul]
    exact mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA x))⟩⟩

lemma neg (hf : Bounded f) : Bounded (fun x => - f x) :=
  ⟨hf.measurable.neg, hf.bound.imp (fun _ h x => by simpa using h x)⟩

lemma sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma abs (hf : Bounded f) : Bounded (fun x => |f x|) :=
  ⟨hf.measurable.abs, hf.bound.imp (fun _ h x => by simpa [Real.norm_eq_abs] using h x)⟩

lemma sum (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Bounded (f i)) :
    Bounded (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma indicator (s : Set α) (hs : MeasurableSet s) : Bounded (s.indicator fun _ => (1 : ℝ)) :=
  of_interval (a := 0) (b := 1) (measurable_const.indicator hs) fun x => by
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

lemma marginal (μ : Measure β) [IsFiniteMeasure μ] {f : α × β → ℝ}
    (hf : Bounded f) : Bounded (fun x => ∫ y, f (x,y) ∂μ) := by
  obtain ⟨B,hB⟩ := hf.bound
  exact ⟨hf.measurable.stronglyMeasurable.integral_prod_right'.measurable,
    ⟨B * μ.real univ, fun x => norm_integral_le_of_norm_le_const (ae_of_all _ (fun y => hB (x,y)))⟩⟩

end Bounded

private theorem hit_measurableSet {H : ℕ} {C : ℝ} (b d : ℕ) (h : ℤ) (p : PoolPrime H C) :
    MeasurableSet {z | p ∈ CodingHitsSpec.hitPrimes H C b d z h} := by
  by_cases hb : p.val.val ∣ b
  · have : {z | p ∈ CodingHitsSpec.hitPrimes H C b d z h} = ∅ := by
      ext z
      simp [CodingHits.memHitPrimes H C b d z h p, hb]
    rw [this]
    exact MeasurableSet.empty
  · have : {z | p ∈ CodingHitsSpec.hitPrimes H C b d z h} =
        (fun z : ProfiniteInt => ProfiniteInt.residue p.val.val
          (z + ((h * (b : ℤ) * (d : ℤ) : ℤ) : ProfiniteInt))) ⁻¹' {0} := by
      ext z
      simp [CodingHits.memHitPrimes H C b d z h p, hb, ProfiniteInt.Divides]
    rw [this]
    exact ((ProfiniteInt.continuous_residue _).measurable.comp
      (continuous_id.add continuous_const).measurable) (measurableSet_singleton _)

private theorem hits_measurable {H : ℕ} {C : ℝ} (b d : ℕ) (h : ℤ) :
    Measurable (fun z => CodingHitsSpec.hitPrimes H C b d z h) := by
  apply measurable_to_countable'
  intro s
  have he : (fun z => CodingHitsSpec.hitPrimes H C b d z h) ⁻¹' {s} =
      ⋂ p : PoolPrime H C, if p ∈ s then {z | p ∈ CodingHitsSpec.hitPrimes H C b d z h}
        else {z | p ∈ CodingHitsSpec.hitPrimes H C b d z h}ᶜ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    rw [Finset.ext_iff]
    apply forall_congr'
    intro p
    by_cases hp : p ∈ s <;> simp [hp]
  rw [he]
  exact MeasurableSet.iInter fun p => by
    split_ifs
    · exact hit_measurableSet b d h p
    · exact (hit_measurableSet b d h p).compl

private theorem average_measurable {H : ℕ} {C D : ℝ} :
    Measurable (fun t : Finset (PoolPrime H C) × Marks H C => markAverage D t.2 t.1) := by
  refine measurable_from_prod_countable_right fun s => ?_
  by_cases hs : s = ∅
  · simp [markAverage, hs]
  · simp only [markAverage, ite_eq_right hs]
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro p _
    exact (measurable_const.ite ((measurable_pi_apply p) measurableSet_Ioi)
      measurable_const).div_const _

private theorem average_bounds {H : ℕ} {C D : ℝ} (hθ : 0 < markProbability H D)
    (hθ₁ : markProbability H D ≤ 1) (w : Marks H C) (s : Finset (PoolPrime H C)) :
    markAverage D w s ∈ Icc 0 (markProbability H D)⁻¹ := by
  have hi : 1 ≤ (markProbability H D)⁻¹ := (one_le_inv₀ hθ).mpr hθ₁
  by_cases hs : s = ∅
  · simp [markAverage, hs, hi]
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  simp only [markAverage, ite_eq_right hs, Set.mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc, zero_mul]
  constructor
  · exact Finset.sum_nonneg fun p _ => div_nonneg (by split_ifs <;> norm_num) hθ.le
  · calc
      _ ≤ ∑ _p ∈ s, (markProbability H D)⁻¹ := Finset.sum_le_sum fun p _ => by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) hθ.le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem hit_bounded {H : ℕ} {C D : ℝ} (b d : ℕ) (h : ℤ)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1) :
    Bounded (fun t : ProfiniteInt × Marks H C => hitWeight H C D b d t.1 h t.2) :=
  Bounded.of_interval (average_measurable.comp
    (((hits_measurable b d h).comp measurable_fst).prodMk measurable_snd))
    (fun t => average_bounds hθ hθ₁ t.2 _)

private theorem origin_bounded {H : ℕ} {C D : ℝ} (b : ℕ)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1) :
    Bounded (fun t : ProfiniteInt × Marks H C => originWeight H C D b t.1 t.2) := by
  convert hit_bounded (C := C) b 1 0 hθ hθ₁ using 1
  exact funext fun t => (CodingHits.hitWeightZero H C D b 1 t.1 t.2).symm

private theorem offOrigin_bounds {H : ℕ} {C D : ℝ} (b d : ℕ) (F : Finset ℤ)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (t : ProfiniteInt × Marks H C) :
    offOriginWeight H C D b d t.1 F t.2 ∈ Icc 0 ((markProbability H D)⁻¹ ^ (F.erase 0).card) := by
  constructor
  · exact Finset.prod_nonneg fun h _ => (average_bounds hθ hθ₁ t.2 _).1
  · simp only [offOriginWeight, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun h _ => (average_bounds hθ hθ₁ t.2 _).1)
      (fun h _ => (average_bounds hθ hθ₁ t.2 _).2)

private theorem offOrigin_bounded {H : ℕ} {C D : ℝ} (b d : ℕ) (F : Finset ℤ)
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1) :
    Bounded (fun t : ProfiniteInt × Marks H C => offOriginWeight H C D b d t.1 F t.2) :=
  Bounded.of_interval
    (Finset.measurable_fun_prod _ fun h _ => (hit_bounded b d h hθ hθ₁).measurable)
    (offOrigin_bounds b d F hθ hθ₁)

open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws
open private divides_local sampleLaw_sum divide_multiply total_ne_top measurable_divide
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior

private theorem hits_congr_pool {H : ℕ} {C : ℝ} {z z' : ProfiniteInt} (b d : ℕ) (h : ℤ)
    (he : ∀ p : PoolPrime H C, z p.val = z' p.val) :
    CodingHitsSpec.hitPrimes H C b d z h = CodingHitsSpec.hitPrimes H C b d z' h := by
  ext p
  rw [CodingHits.memHitPrimes H C b d z h p, CodingHits.memHitPrimes H C b d z' h p,
    divides_local, divides_local]
  change (_ ∧ LocalUniformity.Compatible.residue _ 1
    (z p.val + ((h * (b : ℤ) * (d : ℤ) : ℤ) : ProfiniteInt) p.val) = 0) ↔ _
  rw [he p]
  rfl

private theorem ae_divide {Ω : Type*} [MeasurableSpace Ω] (Q : PrefixData Ω)
    (H b : ℕ) (hb : 0 < b) :
    ∀ᵐ y ∂sampleLaw Q H b, (b : ProfiniteInt) * divide b (Q.z y) = Q.z y := by
  letI : NeZero b := ⟨hb.ne'⟩
  rw [sampleLaw_sum]
  rw [← Measure.sum_coe_finset, Measure.ae_sum_iff]
  intro d
  refine Measure.ae_smul_measure ((ae_map_iff (Q.measurable_D _).aemeasurable ?_).2 ?_) _
  · exact measurableSet_eq_fun (measurable_const.mul
      ((measurable_divide b).comp Q.measurable_z)) Q.measurable_z
  · filter_upwards [] with x
    rw [Q.dilate_z, scale_val (Nat.mul_pos hb (auxiliaryFactor_pos d.property)), Nat.cast_mul]
    rw [mul_assoc]
    change ApDivisionSpec.multiply b (divide b (ApDivisionSpec.multiply b ((d : ProfiniteInt) * Q.z x))) = _
    rw [divide_multiply]
    rfl

private theorem pool_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) {H b : ℕ} {C : ℝ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hn : (auxiliaryFactors H).Nonempty) (c : ℝ)
    {f : ProfiniteInt → ℝ} (hf : Bounded f)
    (hinv : ∀ z z' : ProfiniteInt, (∀ p : PoolPrime H C, z p.val = z' p.val) → f z = f z')
    {g : ((ℕ → ℝ≥0∞) × Bool) → ℝ} (hg : Bounded g) :
    let Q := P.toPrefixData
    (∫ y, g (summary Q H b c y) * f (Q.z y) ∂sampleLaw Q H b) =
      (∫ y, g (summary Q H b c y) ∂sampleLaw Q H b) *
      (∫ x, f ((b : ProfiniteInt) * x) ∂ProfiniteInt.haar) := by
  let Q := P.toPrefixData
  let μ := sampleLaw Q H b
  let a := poolCoordinates Q H C b
  let s := summary Q H b c
  obtain ⟨⟨j,hj,hje⟩,hprod⟩ := CodingDispersion.information P H C b hb hdis hn c
  have hs : Measurable s := by
    have he : s = fun y => j (Q.u y, auxiliaryCoordinates Q H y) := funext hje
    rw [he]
    exact hj.comp (Q.measurable_u.prodMk ((measurable_coordinates _).comp Q.measurable_z))
  have ha : Measurable a := (CodingPosterior.poolIndependence P H C b hb hdis hn).1
  let f₀ : LocalCoordinates (pool H C) → ℝ :=
    fun v => f ((b : ProfiniteInt) * extendCoordinates v)
  have hf₀ : Bounded f₀ := hf.comp (measurable_const.mul measurable_extendCoordinates)
  letI := joint_probability Q H b hn
  letI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure (μ.map s) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure (poolHaar H C) := by
    rw [poolHaar, ← coordinates_law]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_coordinates _).aemeasurable).2
      (ProfiniteInt.haar_probability)
  change (∫ y, g (s y) * f (Q.z y) ∂μ) =
    (∫ y, g (s y) ∂μ) * (∫ x, f ((b : ProfiniteInt) * x) ∂ProfiniteInt.haar)
  have he₁ : (∫ x, f ((b : ProfiniteInt) * x) ∂ProfiniteInt.haar) =
      ∫ v, f₀ v ∂poolHaar H C := by
    rw [poolHaar, ← coordinates_law, integral_map (measurable_coordinates _).aemeasurable
      hf₀.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with x
    apply hinv
    intro p
    simp [extendCoordinates, coordinates, p.property]
  have he₂ : (∫ y, g (s y) ∂μ) = ∫ v, g v ∂μ.map s :=
    (integral_map hs.aemeasurable hg.measurable.aestronglyMeasurable).symm
  rw [he₁, he₂]
  calc
    _ = ∫ y, f₀ (a y) * g (s y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_divide Q H b (admissible_pos hb)] with y hy
      rw [mul_comm]
      congr 1
      apply hinv
      intro p
      rw [← hy]
      simp [a, extendCoordinates, poolCoordinates, p.property]
    _ = ∫ t, f₀ t.1 * g t.2 ∂(poolHaar H C).prod (μ.map s) := by
      change μ.map (fun y => (a y,s y)) = _ at hprod
      rw [← hprod]
      exact (integral_map (ha.prodMk hs).aemeasurable
        (show Measurable (fun t : LocalCoordinates (pool H C) × ((ℕ → ℝ≥0∞) × Bool) =>
          f₀ t.1 * g t.2) from (hf₀.measurable.comp measurable_fst).mul
            (hg.measurable.comp measurable_snd)).aestronglyMeasurable).symm
    _ = _ := by rw [integral_prod_mul, mul_comm]

private theorem posterior_le_one {Ω : Type*} [MeasurableSpace Ω] (Q : PrefixData Ω)
    (H b : ℕ) (y : Ω) (d : ℕ) (hd : d ∈ auxiliaryFactors H) :
    posterior Q H b y d ≤ 1 := by
  have h : weight Q H b y d ≤ totalWeight Q H b y :=
    Finset.single_le_sum (fun _ _ => bot_le) hd
  by_cases h0 : totalWeight Q H b y = 0
  · simp [posterior, h0, le_antisymm (h.trans_eq h0) bot_le]
  calc
    _ ≤ (totalWeight Q H b y)⁻¹ * totalWeight Q H b y := by
      exact mul_le_mul' (le_refl _) h
    _ = 1 := ENNReal.inv_mul_cancel h0 (total_ne_top Q H b y)

private theorem posterior_real_sum {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω)
    {H b : ℕ} {C : ℝ} (hb : AdmissibleMultiplier H C b)
    (hdis : Disjoint (pool H C) (auxiliaryPrimes H)) (hn : (auxiliaryFactors H).Nonempty) :
    let Q := P.toPrefixData
    ∀ᵐ y ∂sampleLaw Q H b, (∑ d ∈ auxiliaryFactors H, (posterior Q H b y d).toReal) = 1 := by
  filter_upwards [(CodingPosterior.posterior P H C b hb hdis hn).2.1] with y hy
  rw [← ENNReal.toReal_sum, hy, ENNReal.toReal_one]
  exact fun d hd => ne_top_of_le_ne_top ENNReal.one_ne_top (posterior_le_one _ _ _ _ _ hd)

private theorem posterior_bounded {Ω : Type*} [MeasurableSpace Ω] (Q : PrefixData Ω)
    (H b d : ℕ) (hd : d ∈ auxiliaryFactors H)
    (hm : Measurable fun y => posterior Q H b y d) :
    Bounded (fun y => (posterior Q H b y d).toReal) :=
  Bounded.of_interval hm.ennreal_toReal (fun y => ⟨ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (posterior_le_one Q H b y d hd)⟩)

private theorem sample_probability {Ω : Type*} [MeasurableSpace Ω] (Q : PrefixData Ω)
    (H b : ℕ) (hn : (auxiliaryFactors H).Nonempty) : IsProbabilityMeasure (sampleLaw Q H b) := by
  letI := joint_probability Q H b hn
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance

private theorem marks_probability {H : ℕ} {C D : ℝ} (hθ : 0 < markProbability H D)
    (hθ₁ : markProbability H D ≤ 1) : IsProbabilityMeasure (marksLaw H C D) := by
  letI := CodingDraws.singleMarkLawProbability H D ⟨hθ.le,hθ₁⟩
  unfold marksLaw
  infer_instance

private theorem integral_weighted_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → ℝ} {f : α × β → ℝ} (hg : Bounded g) (hf : Bounded f) :
    (∫ t, g t.1 * f t ∂μ.prod ν) = ∫ x, g x * (∫ y, f (x,y) ∂ν) ∂μ := by
  rw [integral_prod (fun t => g t.1 * f t)
    ((show Bounded (fun t => g t.1 * f t) from (hg.comp measurable_fst).mul hf).integrable _)]
  simp only [integral_const_mul]

section Rows

variable {Ω : Type*} [MeasurableSpace Ω] {H b : ℕ} {C D : ℝ}
variable {Q : PrefixData Ω} {F : Finset ℤ}

private def rowMass (Q : PrefixData Ω) (H : ℕ) (C D : ℝ) (b : ℕ) (F : Finset ℤ)
    (d : ℕ) (t : Ω × Marks H C) : ℝ :=
  (posterior Q H b t.1 d).toReal * offOriginWeight H C D b d (Q.z t.1) F t.2

private theorem rowMass_nonneg (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (d : ℕ) (t : Ω × Marks H C) : 0 ≤ rowMass Q H C D b F d t :=
  mul_nonneg ENNReal.toReal_nonneg (offOrigin_bounds (C := C) b d F hθ hθ₁ (Q.z t.1,t.2)).1

private theorem rowMass_bounded (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (d : ℕ) (hd : d ∈ auxiliaryFactors H) (hm : Measurable fun y => posterior Q H b y d) :
    Bounded (rowMass Q H C D b F d) := by
  let f : Ω × Marks H C → ProfiniteInt × Marks H C := fun t => (Q.z t.1,t.2)
  have hf : Measurable f := (Q.measurable_z.comp measurable_fst).prodMk measurable_snd
  have ho := (offOrigin_bounded (C := C) b d F hθ hθ₁).comp hf
  have hp := (posterior_bounded Q H b d hd hm).comp
    (measurable_fst : Measurable (Prod.fst : Ω × Marks H C → Ω))
  exact hp.mul ho

private theorem mass_bounded (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (hm : ∀ d, Measurable fun y => posterior Q H b y d) {test : ℕ → ProfiniteInt → ℝ}
    (htest : ∀ d, Bounded (test d)) : Bounded (mass Q H C D b F test) :=
  Bounded.sum _ fun d hd => (rowMass_bounded (C := C) (b := b) (F := F) hθ hθ₁ d hd (hm d)).mul
    ((htest d).comp (Q.measurable_z.comp measurable_fst))

private theorem test_hit_bounded (d : ℕ) (h : ℤ) (p : PoolPrime H C) :
    Bounded (fun z => if p ∈ CodingHitsSpec.hitPrimes H C b d z h then (1 : ℝ) else 0) :=
  by
    have he : (fun z => if p ∈ CodingHitsSpec.hitPrimes H C b d z h then (1 : ℝ) else 0) =
        {z | p ∈ CodingHitsSpec.hitPrimes H C b d z h}.indicator (fun _ => 1) := by
      funext z
      by_cases hz : p ∈ CodingHitsSpec.hitPrimes H C b d z h <;> simp [Set.indicator, hz]
    rw [he]
    exact Bounded.indicator _ (hit_measurableSet b d h p)

private theorem test_inter_bounded (d : ℕ) (h : ℤ) (J : Finset (PoolPrime H C)) :
    Bounded (fun z => if (CodingHitsSpec.hitPrimes H C b d z h ∩ J).Nonempty then (1 : ℝ) else 0) := by
  have hm : MeasurableSet {s : Finset (PoolPrime H C) | (s ∩ J).Nonempty} := MeasurableSet.of_discrete
  have hi := Bounded.indicator _ ((hits_measurable (C := C) b d h) hm)
  convert hi using 1
  funext z
  by_cases hz : (CodingHitsSpec.hitPrimes H C b d z h ∩ J).Nonempty <;>
    simp [Set.indicator, hz]

private theorem adaptive_bounds (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (h : ℤ) (t : Ω × Marks H C) :
    adaptiveMass Q H C D b F h t ∈ Icc 0 (mass Q H C D b F (fun _ _ => 1) t) ∧
    adaptiveMass Q H C D b F h t ≤ logHeight H *
      Real.sqrt (∑ p ∈ eligiblePrimes H C b,
        (mass Q H C D b F (fun d z =>
          if p ∈ CodingHitsSpec.hitPrimes H C b d z h then 1 else 0) t) ^ 2) :=
  by
    let A (p : PoolPrime H C) := mass Q H C D b F (fun d z =>
      if p ∈ CodingHitsSpec.hitPrimes H C b d z h then 1 else 0) t
    let U := mass Q H C D b F (fun _ _ => 1) t
    let I := {J : Finset (PoolPrime H C) //
      J ⊆ eligiblePrimes H C b ∧ (J.card : ℝ) ≤ logHeight H ^ 2}
    let g (J : I) := mass Q H C D b F (fun d z =>
      if (CodingHitsSpec.hitPrimes H C b d z h ∩ J.val).Nonempty then 1 else 0) t
    let J₀ : I := ⟨∅, Finset.empty_subset _, by simpa using sq_nonneg (logHeight H)⟩
    haveI : Nonempty I := ⟨J₀⟩
    have hg (J : I) : g J ≤ U := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (rowMass_nonneg (Q := Q) (b := b) (F := F) hθ hθ₁ d t)
      dsimp only
      split_ifs <;> norm_num
    have hu : BddAbove (Set.range g) := ⟨U, by rintro _ ⟨J,rfl⟩; exact hg J⟩
    have h0 : g J₀ = 0 := by simp [g, J₀, mass]
    have hL : 0 ≤ logHeight H := by
      cases H with
      | zero => simp [logHeight]
      | succ H => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos H)
    change ((⨆ J, g J) ∈ Icc 0 U) ∧ (⨆ J, g J) ≤ logHeight H * √(∑ p ∈ eligiblePrimes H C b, A p ^ 2)
    refine ⟨⟨h0 ▸ le_ciSup hu J₀, ciSup_le hg⟩, ciSup_le fun J => ?_⟩
    calc
      g J ≤ ∑ p ∈ J.val, A p := by
        simp only [A, mass, Finset.sum_comm (s := J.val) (t := auxiliaryFactors H)]
        apply Finset.sum_le_sum
        intro d hd
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (rowMass_nonneg (Q := Q) (b := b) (F := F) hθ hθ₁ d t)
        dsimp only
        split_ifs with hhit
        · obtain ⟨p,hp⟩ := hhit
          obtain ⟨hp₁,hp₂⟩ := Finset.mem_inter.mp hp
          simpa [hp₁] using Finset.single_le_sum
            (f := fun p => if p ∈ CodingHitsSpec.hitPrimes H C b d (Q.z t.1) h then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num) hp₂
        · exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
      _ ≤ √((J.val.card : ℝ)) * √(∑ p ∈ J.val, A p ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt J.val (fun _ => 1) A
      _ ≤ _ := mul_le_mul (by simpa [Real.sqrt_sq hL] using Real.sqrt_le_sqrt J.property.2)
        (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg J.property.1
          (fun p _ _ => sq_nonneg (A p)))) (Real.sqrt_nonneg _) hL

private theorem adaptive_bounded (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (hpost : ∀ d, Measurable fun y => posterior Q H b y d) (h : ℤ) :
    Bounded (adaptiveMass Q H C D b F h) := by
  have hm : Measurable (adaptiveMass Q H C D b F h) := by
    unfold adaptiveMass
    apply Measurable.iSup
    intro J
    exact (mass_bounded hθ hθ₁ hpost (fun d => test_inter_bounded (b := b) d h J.val)).measurable
  have hu : Bounded (mass Q H C D b F (fun _ _ => 1)) :=
    mass_bounded hθ hθ₁ hpost (fun _ => Bounded.const 1)
  obtain ⟨B, hB⟩ := hu.bound
  exact Bounded.of_interval hm fun t =>
    ⟨(adaptive_bounds hθ hθ₁ h t).1.1,
      (adaptive_bounds hθ hθ₁ h t).1.2.trans ((le_abs_self _).trans (by simpa using hB t))⟩


end Rows

private def pairWeight {H : ℕ} {C D : ℝ} (b : ℕ) (F : Finset ℤ)
    (d e : ℕ) (t : ProfiniteInt × Marks H C) : ℝ :=
  originWeight H C D b t.1 t.2 *
    offOriginWeight H C D b d t.1 F t.2 * offOriginWeight H C D b e t.1 F t.2

private def pairCount {H : ℕ} {C : ℝ} (b d e : ℕ) (h : ℤ) (z : ProfiniteInt) : ℝ :=
  ((CodingHitsSpec.hitPrimes H C b d z h ∩ CodingHitsSpec.hitPrimes H C b e z h).card : ℝ)

private theorem pairCount_bounded {H : ℕ} {C : ℝ} (b d e : ℕ) (h : ℤ) :
    Bounded (pairCount (H := H) (C := C) b d e h) := by
  apply Bounded.of_interval (b := ((pool H C).card : ℝ)) (a := 0)
  · let f (t : Finset (PoolPrime H C) × Finset (PoolPrime H C)) := ((t.1 ∩ t.2).card : ℝ)
    let g (z : ProfiniteInt) := (CodingHitsSpec.hitPrimes H C b d z h, CodingHitsSpec.hitPrimes H C b e z h)
    have hf : Measurable f := measurable_of_countable _
    have hg : Measurable g := (hits_measurable (C := C) b d h).prodMk (hits_measurable (C := C) b e h)
    have he : pairCount (H := H) (C := C) b d e h = f ∘ g := by
      funext z
      rfl
    rw [he]
    exact hf.comp hg
  · intro z
    unfold pairCount
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_coe _))⟩

private theorem shared_card_bounded {H : ℕ} {C : ℝ} (b d e : ℕ) (F : Finset ℤ) :
    Bounded (fun z => ((sharedPrimes H C b d e F z).card : ℝ)) := by
  apply Bounded.of_interval (a := 0) (b := ((pool H C).card : ℝ))
  · let g (z : ProfiniteInt) := fun h : F.erase 0 =>
      (CodingHitsSpec.hitPrimes H C b d z h.val, CodingHitsSpec.hitPrimes H C b e z h.val)
    have hg : Measurable g := Measurable.of_eval fun h =>
      (hits_measurable b d h.val).prodMk (hits_measurable b e h.val)
    let f (a : (F.erase 0) → Finset (PoolPrime H C) × Finset (PoolPrime H C)) :=
      (((F.erase 0).attach.biUnion (fun h => (a h).1)) ∩
        ((F.erase 0).attach.biUnion (fun h => (a h).2))).card
    have hf : Measurable (fun a => (f a : ℝ)) := measurable_of_countable _
    convert hf.comp hg using 1
    funext z
    congr 1
    unfold sharedPrimes f
    congr 2 <;> (ext p; simp [g, Finset.mem_biUnion])
  · intro z
    exact ⟨by positivity, by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_coe _)⟩

private lemma shared_card_le {H : ℕ} {C : ℝ} (b d e : ℕ) {F : Finset ℤ}
    {h : ℤ} (hh : h ∈ F.erase 0) (z : ProfiniteInt) :
    pairCount (H := H) (C := C) b d e h z ≤ (sharedPrimes H C b d e F z).card := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_inter.mp hp
  exact Finset.mem_inter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨h,hh,hp₁⟩, Finset.mem_biUnion.mpr ⟨h,hh,hp₂⟩⟩

private theorem pairWeight_bounded {H b : ℕ} {C D : ℝ} {F : Finset ℤ}
    (ht : 0 < markProbability H D) (ht' : markProbability H D ≤ 1) (d e : ℕ) :
    Bounded (pairWeight (H := H) (C := C) (D := D) b F d e) :=
  ((origin_bounded b ht ht').mul (offOrigin_bounded b d F ht ht')).mul
    (offOrigin_bounded b e F ht ht')

private theorem pairWeight_congr {H b : ℕ} {C D : ℝ} {F : Finset ℤ} {d e : ℕ}
    {z z' : ProfiniteInt} (he : ∀ p : PoolPrime H C, z p.val = z' p.val) (w : Marks H C) :
    pairWeight (D := D) b F d e (z,w) = pairWeight (D := D) b F d e (z',w) := by
  unfold pairWeight
  have ho : originWeight H C D b z w = originWeight H C D b z' w := by
    rw [← CodingHits.hitWeightZero H C D b d z w, ← CodingHits.hitWeightZero H C D b d z' w]
    simp only [hitWeight, hits_congr_pool b d 0 he]
  have hr (a : ℕ) : offOriginWeight H C D b a z F w = offOriginWeight H C D b a z' F w := by
    apply Finset.prod_congr rfl
    intro h _
    simp only [hitWeight, hits_congr_pool b a h he]
  simp only [ho, hr]

private theorem pairWeight_nonneg {H b : ℕ} {C D : ℝ} {F : Finset ℤ}
    (ht : 0 < markProbability H D) (ht' : markProbability H D ≤ 1) (d e : ℕ)
    (t : ProfiniteInt × Marks H C) :
    0 ≤ pairWeight (D := D) b F d e t :=
  mul_nonneg (mul_nonneg (average_bounds ht ht' t.2 _).1 (offOrigin_bounds b d F ht ht' t).1)
    (offOrigin_bounds b e F ht ht' t).1

private def goodFlag (s : (ℕ → ℝ≥0∞) × Bool) : ℝ := if s.2 then 1 else 0

private theorem flag_bounded : Bounded goodFlag :=
  by
    convert Bounded.indicator _ (measurable_snd (measurableSet_singleton true)) using 1
    funext s
    cases s.2 <;> simp [goodFlag, Set.indicator]

private theorem flag_summary {Ω : Type*} [MeasurableSpace Ω] (Q : PrefixData Ω)
    (H b : ℕ) (c : ℝ) (y : Ω) :
    goodFlag (summary Q H b c y) = (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ)) y := by
  by_cases hy : y ∈ CodingDispersionSpec.Good Q H b c <;> simp [goodFlag, summary, hy, Set.indicator]

private theorem weighted_pair {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω)
    {H b : ℕ} {C D : ℝ} {F : Finset ℤ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hn : (auxiliaryFactors H).Nonempty)
    (ht : 0 < markProbability H D) (ht' : markProbability H D ≤ 1)
    (c : ℝ) {d e : ℕ} (hd : d ∈ auxiliaryFactors H) (he : e ∈ auxiliaryFactors H)
    {k : ProfiniteInt → ℝ} (hk : Bounded k)
    (hki : ∀ z z' : ProfiniteInt, (∀ p : PoolPrime H C, z p.val = z' p.val) → k z = k z') :
    let Q := P.toPrefixData
    let G := (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ))
    let a := fun y j => (posterior Q H b y j).toReal
    let f := fun z => ∫ w, pairWeight (D := D) b F d e (z,w) * k z ∂marksLaw H C D
    (∫ t, (G t.1 * a t.1 d * a t.1 e) *
      (pairWeight (D := D) b F d e (Q.z t.1,t.2) * k (Q.z t.1)) ∂law Q H C D b) =
    (∫ y, G y * a y d * a y e ∂sampleLaw Q H b) *
      (∫ x, f ((b : ProfiniteInt) * x) ∂ProfiniteInt.haar) := by
  intro Q G a f
  letI := sample_probability Q H b hn
  letI := marks_probability (C := C) ht ht'
  let m := fun t : ProfiniteInt × Marks H C => pairWeight (D := D) b F d e t * k t.1
  have hm : Bounded m := (pairWeight_bounded ht ht' d e).mul (hk.comp measurable_fst)
  have hpost := (CodingPosterior.posterior P H C b hb hdis hn).1
  have hG : Bounded G := Bounded.indicator _ (measurable_good Q H b c)
  have ha j hj : Bounded (fun y => a y j) := posterior_bounded Q H b j hj (hpost j)
  change (∫ t, (G t.1 * a t.1 d * a t.1 e) *
    m (Q.z t.1,t.2) ∂(sampleLaw Q H b).prod (marksLaw H C D)) = _
  have hmp : Bounded (fun t : Ω × Marks H C => m (Q.z t.1,t.2)) :=
    hm.comp ((Q.measurable_z.comp measurable_fst).prodMk measurable_snd)
  rw [integral_weighted_prod ((hG.mul (ha d hd)).mul (ha e he)) hmp]
  let g (s : (ℕ → ℝ≥0∞) × Bool) :=
    goodFlag s * min 1 (s.1 d).toReal * min 1 (s.1 e).toReal
  have hclamp (j : ℕ) : Bounded (fun s : (ℕ → ℝ≥0∞) × Bool => min 1 (s.1 j).toReal) :=
    Bounded.of_interval ((measurable_const).min (((measurable_pi_apply j).comp measurable_fst).ennreal_toReal))
      (fun s => ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩)
  have hg : Bounded g := (flag_bounded.mul (hclamp d)).mul (hclamp e)
  have hge (y : Ω) : g (summary Q H b c y) = G y * a y d * a y e := by
    have hle (j : ℕ) (hj : j ∈ auxiliaryFactors H) : a y j ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (posterior_le_one Q H b y j hj)
    have hflag : goodFlag (summary Q H b c y) = G y := flag_summary Q H b c y
    change goodFlag (summary Q H b c y) * min 1 (a y d) * min 1 (a y e) = _
    rw [hflag, min_eq_right (hle d hd), min_eq_right (hle e he)]
  have hf : Bounded f := Bounded.marginal _ hm
  have hfi z z' (hp : ∀ p : PoolPrime H C, z p.val = z' p.val) : f z = f z' := by
    apply integral_congr_ae
    filter_upwards [] with w
    rw [pairWeight_congr hp w, hki z z' hp]
  have hp := pool_integral P hb hdis hn c hf hfi hg
  change (∫ y, g (summary Q H b c y) * f (Q.z y) ∂sampleLaw Q H b) =
    (∫ y, g (summary Q H b c y) ∂sampleLaw Q H b) * _ at hp
  simp only [hge] at hp
  exact hp

private theorem mixture_second
    {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω)
    {H b : ℕ} {C D : ℝ} {F : Finset ℤ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hn : (auxiliaryFactors H).Nonempty)
    (ht : 0 < markProbability H D) (ht' : markProbability H D ≤ 1)
    (c : ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (k : ℕ → ℕ → ProfiniteInt → ℝ)
    (hk : ∀ d e, Bounded (k d e))
    (hki : ∀ d e z z', (∀ p : PoolPrime H C, z p.val = z' p.val) → k d e z = k d e z')
    (hm : ∀ d ∈ auxiliaryFactors H, ∀ e ∈ auxiliaryFactors H,
      (∫ x, ∫ w, pairWeight (C := C) (D := D) b F d e ((b : ProfiniteInt) * x,w) *
        k d e ((b : ProfiniteInt) * x) ∂marksLaw H C D ∂ProfiniteInt.haar) ≤
        A + if d = e then B else 0) :
    let Q := P.toPrefixData
    let G := (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ))
    let T := fun (t : Ω × Marks H C) d e =>
      (G t.1 * (posterior Q H b t.1 d).toReal * (posterior Q H b t.1 e).toReal) *
        (pairWeight (D := D) b F d e (Q.z t.1,t.2) * k d e (Q.z t.1))
    (∫ t, ∑ d ∈ auxiliaryFactors H, ∑ e ∈ auxiliaryFactors H, T t d e ∂law Q H C D b) ≤
      (A + B * Real.exp (-c * logLogHeight H ^ 2)) * ∫ y, G y ∂sampleLaw Q H b := by
  intro Q G T
  let a := fun y d => (posterior Q H b y d).toReal
  let S := auxiliaryFactors H
  let μ := sampleLaw Q H b
  let ν := law Q H C D b
  let δ := Real.exp (-c * logLogHeight H ^ 2)
  letI : IsProbabilityMeasure μ := sample_probability Q H b hn
  letI := marks_probability (C := C) ht ht'
  letI : IsProbabilityMeasure ν := by unfold ν law; infer_instance
  have hpost := (CodingPosterior.posterior P H C b hb hdis hn).1
  have hG : Bounded G := Bounded.indicator _ (measurable_good Q H b c)
  have ha d hd : Bounded (fun y => a y d) := posterior_bounded Q H b d hd (hpost d)
  let g d e (y : Ω) := G y * a y d * a y e
  have hg d hd e he : Bounded (g d e) := (hG.mul (ha d hd)).mul (ha e he)
  have hgn d e y : 0 ≤ g d e y :=
    mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) y) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have hT d hd e he : Bounded (fun t => T t d e) :=
    ((hg d hd e he).comp measurable_fst).mul
      (((pairWeight_bounded ht ht' d e).comp ((Q.measurable_z.comp measurable_fst).prodMk measurable_snd)).mul
        ((hk d e).comp (Q.measurable_z.comp measurable_fst)))
  change (∫ t, ∑ d ∈ S, ∑ e ∈ S, T t d e ∂ν) ≤ _
  rw [integral_finsetSum _ (fun d hd => (Bounded.sum _ fun e he => hT d hd e he).integrable ν)]
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (∫ y, g d e y ∂μ) * (A + if d = e then B else 0) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [integral_finsetSum _ (fun e he => (hT d hd e he).integrable ν)]
      apply Finset.sum_le_sum
      intro e he
      change (∫ t, T t d e ∂ν) ≤ _
      rw [weighted_pair (F := F) P hb hdis hn ht ht' c hd he (hk d e) (hki d e)]
      exact mul_le_mul_of_nonneg_left (hm d hd e he) (integral_nonneg (hgn d e))
    _ = ∫ y, ∑ d ∈ S, ∑ e ∈ S, g d e y * (A + if d = e then B else 0) ∂μ := by
      rw [integral_finsetSum _ (fun d hd => (Bounded.sum _ fun e he =>
        (hg d hd e he).mul (Bounded.const _)).integrable μ)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [integral_finsetSum _ (fun e he => ((hg d hd e he).mul (Bounded.const _)).integrable μ)]
      simp only [integral_mul_const]
      rfl
    _ ≤ ∫ y, (A + B * δ) * G y ∂μ := by
      apply integral_mono_ae (Bounded.sum _ (fun d hd => Bounded.sum _ fun e he =>
        (hg d hd e he).mul (Bounded.const _)) |>.integrable μ)
        ((Bounded.const _).mul hG |>.integrable μ)
      filter_upwards [posterior_real_sum P hb hdis hn] with y hy
      change (∑ d ∈ S, a y d) = 1 at hy
      by_cases hyG : y ∈ CodingDispersionSpec.Good Q H b c
      · have hδ (d : ℕ) (hd : d ∈ S) : a y d ≤ δ := by
          simpa only [a, δ, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hyG d hd)
        have h1 (d : ℕ) (hd : d ∈ S) :
            ∑ e ∈ S, a y e * (A + if d = e then B else 0) = A + a y d * B := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hy, one_mul,
            mul_ite, mul_zero]
          congr 1
          rw [Finset.sum_eq_single d]
          · simp
          · intro e _ hed
            simp [Ne.symm hed]
          · exact fun h => (h hd).elim
        have hg1 : G y = 1 := by simp [G, hyG]
        change (∑ d ∈ S, ∑ e ∈ S, g d e y * (A + if d = e then B else 0)) ≤ (A + B * δ) * G y
        simp only [g, hg1, one_mul, mul_assoc, ← Finset.mul_sum, mul_one]
        calc
          _ = ∑ d ∈ S, a y d * (A + a y d * B) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [h1 d hd]
          _ ≤ ∑ d ∈ S, a y d * (A + B * δ) := by
            apply Finset.sum_le_sum
            intro d hd
            have hmul : a y d * B ≤ B * δ := by
              rw [mul_comm B δ]
              exact mul_le_mul_of_nonneg_right (hδ d hd) hB
            exact mul_le_mul_of_nonneg_left (add_le_add_right hmul A) ENNReal.toReal_nonneg
          _ = _ := by rw [← Finset.sum_mul, hy, one_mul]
      · simp [g, G, hyG]
    _ = _ := integral_const_mul _ _

private theorem power_overlap_bounded {H b : ℕ} {C : ℝ} (d e : ℕ) (F : Finset ℤ)
    (r : ℝ) (hr : 1 ≤ r) :
    Bounded (fun z => r ^ (sharedPrimes H C b d e F z).card) := by
  have hme : Measurable (fun z => (sharedPrimes H C b d e F z).card) := by
    apply measurable_to_countable'
    intro n
    have he : {z : ProfiniteInt | (sharedPrimes H C b d e F z).card = n} =
        {z : ProfiniteInt | ((sharedPrimes H C b d e F z).card : ℝ) = (n : ℝ)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Nat.cast_inj]
    change MeasurableSet {z : ProfiniteInt | (sharedPrimes H C b d e F z).card = n}
    rw [he]
    exact (shared_card_bounded b d e F).measurable (measurableSet_singleton (n : ℝ))
  exact Bounded.of_interval ((measurable_of_countable (fun n : ℕ => r ^ n)).comp hme)
    fun z => ⟨pow_nonneg (by linarith) _, pow_le_pow_right₀ hr (Finset.card_le_univ _)⟩

private theorem marked_pair_bound {H b : ℕ} {C D : ℝ} {F : Finset ℤ}
    (ht : 0 < markProbability H D) (ht' : markProbability H D ≤ 1)
    {d e : ℕ} {k : ProfiniteInt → ℝ} (hk : Bounded k) (hk0 : ∀ z, 0 ≤ k z)
    (hun : ∀ z, (∫ w, originWeight H C D b z w ∂marksLaw H C D) = 1)
    (hov : d ≠ e → ∀ z, (∫ w, pairWeight (D := D) b F d e (z,w) ∂marksLaw H C D) ≤
      (markProbability H D)⁻¹ ^ (sharedPrimes H C b d e F z).card)
    {A M : ℝ} (hA0 : 0 ≤ A) (hM : ∀ z, k z ≤ M)
    (hA : d ≠ e → (∫ x, (markProbability H D)⁻¹ ^
          (sharedPrimes H C b d e F ((b : ProfiniteInt) * x)).card *
        k ((b : ProfiniteInt) * x) ∂ProfiniteInt.haar) ≤ A) :
    (∫ x, ∫ w, pairWeight (D := D) b F d e ((b : ProfiniteInt) * x,w) *
        k ((b : ProfiniteInt) * x) ∂marksLaw H C D ∂ProfiniteInt.haar) ≤
      A + if d = e then M * (markProbability H D)⁻¹ ^ (2 * (F.erase 0).card) else 0 := by
  letI := marks_probability (C := C) ht ht'
  letI := ProfiniteInt.haar_probability
  let r := (markProbability H D)⁻¹
  have hr : 1 ≤ r := (one_le_inv₀ ht).mpr ht'
  let z (x : ProfiniteInt) := (b : ProfiniteInt) * x
  have hz : Measurable z := measurable_const.mul measurable_id
  let f (t : ProfiniteInt × Marks H C) := pairWeight (D := D) b F d e t * k t.1
  have hf : Bounded f := (pairWeight_bounded ht ht' d e).mul (hk.comp measurable_fst)
  by_cases hd : d = e
  · rw [ite_eq_left hd]
    apply le_trans _ (le_add_of_nonneg_left hA0)
    calc
      _ ≤ ∫ _x : ProfiniteInt, M * r ^ (2 * (F.erase 0).card) ∂ProfiniteInt.haar := by
        apply integral_mono ((Bounded.marginal _ hf).comp hz |>.integrable _)
          (integrable_const _)
        intro x
        calc
          _ ≤ ∫ w, originWeight H C D b (z x) w * (M * r ^ (2 * (F.erase 0).card))
              ∂marksLaw H C D := by
            apply integral_mono ((hf.comp (measurable_const.prodMk measurable_id)).integrable _)
              (((origin_bounded b ht ht').comp (measurable_const.prodMk measurable_id)).mul
                (Bounded.const _) |>.integrable _)
            intro w
            have hw := (average_bounds ht ht' w (originPrimes H C b (z x))).1
            have h1 := offOrigin_bounds b d F ht ht' (z x,w)
            have h2 := offOrigin_bounds b e F ht ht' (z x,w)
            change pairWeight (D := D) b F d e (z x,w) * k (z x) ≤ _
            rw [pairWeight, mul_assoc, mul_assoc, pow_mul, pow_two]
            apply mul_le_mul_of_nonneg_left _ hw
            calc
              _ ≤ r ^ (F.erase 0).card * (r ^ (F.erase 0).card * M) :=
                mul_le_mul h1.2 (mul_le_mul h2.2 (hM _) (hk0 _) (pow_nonneg (by linarith) _))
                  (mul_nonneg h2.1 (hk0 _)) (pow_nonneg (by linarith) _)
              _ = _ := by ring
          _ = _ := by rw [integral_mul_const, hun, one_mul]
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  · rw [ite_eq_right hd, add_zero]
    refine le_trans ?_ (hA hd)
    apply integral_mono ((Bounded.marginal _ hf).comp hz |>.integrable _)
      (((power_overlap_bounded d e F r hr).mul hk).comp hz |>.integrable _)
    intro x
    change (∫ w, pairWeight (D := D) b F d e (z x,w) * k (z x) ∂marksLaw H C D) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hov hd _) (hk0 _)

private theorem pool_card_bound {H : ℕ} {C : ℝ} (hL : 1 ≤ logHeight H) :
    ((pool H C).card : ℝ) ≤ logHeight H ^ (2*C) := by
  let q := logHeight H ^ (2*C)
  have hs : (pool H C).map CodingDraws.primeValue ⊆ Finset.Icc 1 ⌊q⌋₊ := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_Icc.mpr ⟨p.property.pos, Nat.le_floor ((pool_bounds hp).2)⟩
  have hn := Finset.card_le_card hs
  rw [Finset.card_map, Nat.card_Icc] at hn
  have hh : (pool H C).card ≤ ⌊q⌋₊ := by omega
  exact (by exact_mod_cast hh : ((pool H C).card : ℝ) ≤ (⌊q⌋₊ : ℝ)).trans
    (Nat.floor_le (Real.rpow_nonneg (by linarith) _))

private theorem exp_posterior_limit (c v : ℝ) (hc : 0 < c) :
    Tendsto (fun H : ℕ => logHeight H ^ v * Real.exp (-c * logLogHeight H ^ 2))
      atTop (𝓝 0) := by
  have hb : Tendsto (fun H : ℕ => v * logLogHeight H - c * logLogHeight H ^ 2) atTop atBot := by
    apply tendsto_atBot.2
    intro B
    filter_upwards [logLogHeight_atTop.eventually_ge_atTop
      (max 1 (max ((|v| + |B| + 1) / c) 0))] with H h
    have hℓ : 1 ≤ logLogHeight H := (le_max_left _ _).trans h
    have hv : |v| + |B| + 1 ≤ c * logLogHeight H := by
      rw [mul_comm, ← div_le_iff₀ hc]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans h)
    nlinarith [le_abs_self v, neg_abs_le B,
      mul_nonneg (show 0 ≤ logLogHeight H - 1 by linarith)
        (show 0 ≤ |B| by positivity),
      mul_nonneg (show 0 ≤ logLogHeight H by linarith)
        (show 0 ≤ c * logLogHeight H - (|v| + |B| + 1) by linarith),
      mul_nonneg (show 0 ≤ logLogHeight H by linarith) (sub_nonneg.mpr (le_abs_self v))]
  apply (Real.tendsto_exp_atBot.comp hb).congr'
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1] with H hL
  rw [Function.comp_apply, Real.rpow_def_of_pos (by linarith : 0 < logHeight H), ← Real.exp_add]
  congr 1
  unfold logLogHeight
  ring

private theorem pair_expansion {Ω : Type*} [MeasurableSpace Ω] {H b : ℕ} {C D : ℝ}
    (Q : PrefixData Ω) (F : Finset ℤ) (c : ℝ) (t : Ω × Marks H C)
    (k : ℕ → ℕ → ProfiniteInt → ℝ) :
    (∑ d ∈ auxiliaryFactors H, ∑ e ∈ auxiliaryFactors H,
      ((CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ)) t.1 *
        (posterior Q H b t.1 d).toReal * (posterior Q H b t.1 e).toReal) *
        (pairWeight (D := D) b F d e (Q.z t.1,t.2) * k d e (Q.z t.1))) =
      (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ)) t.1 * originWeight H C D b (Q.z t.1) t.2 *
        ∑ d ∈ auxiliaryFactors H, ∑ e ∈ auxiliaryFactors H,
          rowMass Q H C D b F d t * rowMass Q H C D b F e t * k d e (Q.z t.1) := by
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  simp only [pairWeight, rowMass]
  ring

private theorem intersect_count {H b d e : ℕ} {C : ℝ} (h : ℤ) (z : ProfiniteInt) :
    (∑ p ∈ eligiblePrimes H C b, (if p ∈ CodingHitsSpec.hitPrimes H C b d z h then (1 : ℝ) else 0) *
      (if p ∈ CodingHitsSpec.hitPrimes H C b e z h then (1 : ℝ) else 0)) =
      pairCount (H := H) (C := C) b d e h z := by
  let S := CodingHitsSpec.hitPrimes H C b d z h
  let T := CodingHitsSpec.hitPrimes H C b e z h
  have he : (eligiblePrimes H C b).filter (fun p => p ∈ S ∧ p ∈ T) = S ∩ T := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun hp => hp.2, fun hp => ⟨(Finset.mem_filter.mp hp.1).1,hp⟩⟩
  change (∑ p ∈ eligiblePrimes H C b, (if p ∈ S then (1 : ℝ) else 0) *
    (if p ∈ T then 1 else 0)) = ((S ∩ T).card : ℝ)
  calc
    _ = ∑ p ∈ eligiblePrimes H C b, if p ∈ S ∧ p ∈ T then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs,ht]
    _ = _ := by rw [← Finset.sum_filter, he]; simp

private theorem adaptive_expansion {Ω : Type*} [MeasurableSpace Ω] {H b : ℕ} {C D : ℝ}
    (Q : PrefixData Ω) (F : Finset ℤ) (h : ℤ) (t : Ω × Marks H C) :
    (∑ p ∈ eligiblePrimes H C b,
      (mass Q H C D b F (fun d z =>
        if p ∈ CodingHitsSpec.hitPrimes H C b d z h then 1 else 0) t) ^ 2) =
    ∑ d ∈ auxiliaryFactors H, ∑ e ∈ auxiliaryFactors H,
      rowMass Q H C D b F d t * rowMass Q H C D b F e t * pairCount (H := H) (C := C) b d e h (Q.z t.1) := by
  simp only [mass, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← intersect_count, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [rowMass]
  ring

private theorem eventually_power_small (r K : ℝ) (hr : r < 0) :
    Tendsto (fun H : ℕ => K * logHeight H ^ r) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := K)).mul
    ((tendsto_rpow_neg_atTop (show 0 < -r by linarith)).comp logHeight_atTop)

private theorem good_bound {Ω : Type*} [MeasurableSpace Ω] {H b : ℕ}
    (Q : PrefixData Ω) (c : ℝ) [IsProbabilityMeasure (sampleLaw Q H b)] :
    (∫ y, (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ)) y ∂sampleLaw Q H b) ≤ 1 := by
  let f := (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ))
  calc
    _ ≤ ∫ _y : Ω, (1 : ℝ) ∂sampleLaw Q H b := by
      apply integral_mono ((Bounded.indicator _ (measurable_good Q H b c)).integrable _) (integrable_const _)
      intro y
      change (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ)) y ≤ 1
      by_cases hy : y ∈ CodingDispersionSpec.Good Q H b c
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]; exact zero_le_one
    _ = _ := by simp

theorem adaptiveSecondMoment : adaptiveSecondMomentStatement := by
  intro F hF h hh C D hD hCD c ε hc hε
  obtain ⟨K,hK,hres⟩ := CodingOverlap.residueMoments F
  let v := 2 * C + D * (2 * ((F.erase 0).card : ℝ)) + 2
  have hsmall₁ := (eventually_power_small (3 - C + D) K (by linarith)).eventually
    (gt_mem_nhds (show 0 < ε / 2 by positivity))
  have hsmall₂ := (exp_posterior_limit c v hc).eventually
    (gt_mem_nhds (show 0 < ε / 2 by positivity))
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1, hsmall₁,hsmall₂,
    hres C D hD hCD, CodingOverlap.unbiasedWeights F hF C D hD hCD,
    CodingOverlap.markOverlap F hF C D hD hCD, CodingBins.validDraws C D hD hCD,
    CodingBins.separatedPrimes C D hD hCD ∅] with H hL hs₁ hs₂ hres hun hov hvalid hdis
  intro Ω _ P b hb
  let Q := P.toPrefixData
  let L := logHeight H
  have hLp : 0 < L := by linarith
  let r := (markProbability H D)⁻¹
  have ht := markProbability_bounds hL (show 0 ≤ D by linarith)
  letI := sample_probability Q H b hvalid.2.2.1
  let A := K * L ^ (1-C+D)
  let M := (pool H C).card
  let B := (M : ℝ) * r ^ (2 * (F.erase 0).card)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr ht.1.le) _)
  have hbound := mixture_second (F := F) P hb hdis.1 hvalid.2.2.1 ht.1 ht.2 c A B hA hB
    (fun d e => pairCount (H := H) (C := C) b d e h) (fun d e => pairCount_bounded (H := H) (C := C) b d e h)
    (fun d e z z' hz => by simp only [pairCount, hits_congr_pool b d h hz, hits_congr_pool b e h hz])
    (fun d hd e he => marked_pair_bound (F := F) ht.1 ht.2 (pairCount_bounded (H := H) (C := C) b d e h)
      (fun _ => by unfold pairCount; positivity) (fun z => (hun b d hb hd z).1)
      (fun hne z => hov b d e hb hd he hne z)
      hA (M := (M : ℝ)) (fun z => by
        unfold pairCount M
        exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_coe (pool H C))))
      (fun hne => by
        refine le_trans ?_ (hres b d e hb hd he hne).2
        letI := ProfiniteInt.haar_probability
        have hz : Measurable (fun x : ProfiniteInt => (b : ProfiniteInt) * x) :=
          measurable_const.mul measurable_id
        have hp := power_overlap_bounded (H := H) (C := C) (b := b) d e F r ((one_le_inv₀ ht.1).mpr ht.2)
        apply integral_mono (((hp.mul (pairCount_bounded (H := H) (C := C) b d e h)).comp hz).integrable _)
          ((((shared_card_bounded (H := H) (C := C) b d e F).mul hp).comp hz).integrable _)
        intro x
        change r ^ (sharedPrimes H C b d e F ((b : ProfiniteInt) * x)).card *
          pairCount (H := H) (C := C) b d e h ((b : ProfiniteInt) * x) ≤
          ((sharedPrimes H C b d e F ((b : ProfiniteInt) * x)).card : ℝ) *
            r ^ (sharedPrimes H C b d e F ((b : ProfiniteInt) * x)).card
        rw [mul_comm ((sharedPrimes H C b d e F ((b : ProfiniteInt) * x)).card : ℝ)]
        exact mul_le_mul_of_nonneg_left (shared_card_le b d e hh _)
          (pow_nonneg (inv_nonneg.mpr ht.1.le) _)))
  simp only [pair_expansion, ← adaptive_expansion] at hbound
  refine hbound.trans ((mul_le_of_le_one_right (by positivity) (good_bound Q c)).trans ?_)
  have hr : r = L ^ D := by
    change (L ^ (-D))⁻¹ = L ^ D
    rw [Real.rpow_neg hLp.le, inv_inv]
  have he : r ^ (2 * (F.erase 0).card) = L ^ (D * (2 * ((F.erase 0).card : ℝ))) := by
    rw [hr,
      ← Real.rpow_mul_natCast hLp.le]
    push_cast
    rfl
  have hBL : B ≤ L ^ (2 * C + D * (2 * ((F.erase 0).card : ℝ))) := by
    change (M : ℝ) * r ^ (2 * (F.erase 0).card) ≤ _
    rw [he, Real.rpow_add hLp]
    exact mul_le_mul_of_nonneg_right (pool_card_bound hL.le) (by positivity)
  have hsA : L ^ (2:ℝ) * A < ε / 2 := by
    change K * L ^ (3 - C + D) < ε / 2 at hs₁
    change L ^ (2:ℝ) * (K * L ^ (1-C+D)) < _
    rw [mul_left_comm, ← Real.rpow_add hLp, show 2 + (1 - C + D) = 3 - C + D by ring]
    exact hs₁
  have hsB : L ^ (2:ℝ) * (B * Real.exp (-c * logLogHeight H ^ 2)) < ε / 2 := by
    calc
      _ ≤ L ^ (2:ℝ) * (L ^ (2 * C + D * (2 * ((F.erase 0).card : ℝ))) *
          Real.exp (-c * logLogHeight H ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBL (by positivity)) (by positivity)
      _ < ε / 2 := by
        rw [← mul_assoc, ← Real.rpow_add hLp, show 2 + (2 * C + D * (2 * ((F.erase 0).card : ℝ))) = v by dsimp [v]; ring]
        exact hs₂
  rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLp _), mul_comm,
    mul_add]
  linarith

private theorem weighted_first {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω)
    {H b : ℕ} {C D : ℝ} {F : Finset ℤ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hn : (auxiliaryFactors H).Nonempty)
    (ht : 0 < markProbability H D) (ht' : markProbability H D ≤ 1)
    (hF : 0 ∈ F)
    (hun : ∀ d ∈ auxiliaryFactors H, ∀ z : ProfiniteInt,
      (∫ w, originWeight H C D b z w ∂marksLaw H C D) = 1 ∧
      (∫ w, rowWeight H C D b d z F w ∂marksLaw H C D) = 1)
    {g : Ω → ℝ} (hg : Bounded g) :
    let Q := P.toPrefixData
    let O := fun t : Ω × Marks H C => originWeight H C D b (Q.z t.1) t.2
    let U := mass Q H C D b F (fun _ _ => 1)
    ((∫ t, g t.1 * O t ∂law Q H C D b) = ∫ y, g y ∂sampleLaw Q H b) ∧
    ((∫ t, g t.1 * (O t * U t) ∂law Q H C D b) = ∫ y, g y ∂sampleLaw Q H b) := by
  intro Q O U
  let μ := sampleLaw Q H b
  let ν := marksLaw H C D
  letI : IsProbabilityMeasure μ := sample_probability Q H b hn
  letI : IsProbabilityMeasure ν := marks_probability ht ht'
  have ho : Bounded O := (origin_bounded b ht ht').comp
    ((Q.measurable_z.comp measurable_fst).prodMk measurable_snd)
  have hp := (CodingPosterior.posterior P H C b hb hdis hn).1
  have hu : Bounded U := mass_bounded ht ht' hp (fun _ => Bounded.const _)
  constructor
  · change (∫ t, g t.1 * O t ∂μ.prod ν) = _
    rw [integral_weighted_prod hg ho]
    obtain ⟨d,hd⟩ := hn
    apply integral_congr_ae
    filter_upwards [] with y
    change g y * (∫ w, originWeight H C D b (Q.z y) w ∂ν) = g y
    rw [(hun d hd (Q.z y)).1, mul_one]
  · change (∫ t, g t.1 * (O t * U t) ∂μ.prod ν) = _
    rw [integral_weighted_prod hg (ho.mul hu)]
    apply integral_congr_ae
    filter_upwards [posterior_real_sum P hb hdis hn] with y hy
    change g y * (∫ w, O (y,w) * U (y,w) ∂ν) = g y
    suffices he : (∫ w, O (y,w) * U (y,w) ∂ν) = 1 by rw [he, mul_one]
    have hz : Measurable (fun w : Marks H C => (y,w)) := measurable_const.prodMk measurable_id
    have heq : (fun w => O (y,w) * U (y,w)) =
        fun w => ∑ d ∈ auxiliaryFactors H, (posterior Q H b y d).toReal *
          (O (y,w) * offOriginWeight H C D b d (Q.z y) F w) := by
      funext w
      simp only [U, mass, mul_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [heq, integral_finsetSum _]
    · simp only [integral_const_mul, O, ← CodingHits.rowWeightSplit H C D b _ _ F _ hF]
      calc
        _ = ∑ d ∈ auxiliaryFactors H, (posterior Q H b y d).toReal := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [(hun d hd _).2, mul_one]
        _ = 1 := hy
    · intro d hd
      let f (t : ProfiniteInt × Marks H C) := offOriginWeight H C D b d t.1 F t.2
      have hf : Bounded f := offOrigin_bounded (C := C) b d F ht ht'
      let j (w : Marks H C) := (Q.z y,w)
      have hj : Measurable j := measurable_const.prodMk measurable_id
      have hrow : Bounded (f ∘ j) := hf.comp hj
      change Integrable (fun w => (posterior Q H b y d).toReal * (O (y,w) * (f ∘ j) w)) ν
      exact ((Bounded.const _).mul ((ho.comp hz).mul hrow)).integrable ν

private theorem elementary_young {x a : ℝ} (ha : 0 < a) : |x| ≤ a + a⁻¹ * x ^ 2 := by
  apply le_of_mul_le_mul_right _ ha
  rw [add_mul, mul_right_comm a⁻¹, inv_mul_cancel₀ ha.ne', one_mul]
  nlinarith [sq_nonneg (|x| - a), sq_abs x, sq_nonneg a]

private theorem good_bad_bound {Ω : Type*} [MeasurableSpace Ω] (Q : PrefixData Ω)
    {H b : ℕ} {C D : ℝ} {F : Finset ℤ} {c ε a : ℝ}
    (ha : 0 < a) (hε : 0 ≤ ε) (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    [IsProbabilityMeasure (sampleLaw Q H b)] [IsProbabilityMeasure (marksLaw H C D)]
    (hpost : ∀ d, Measurable fun y => posterior Q H b y d)
    (bad : sampleLaw Q H b (CodingDispersionSpec.Good Q H b c)ᶜ ≤ ENNReal.ofReal ε)
    {X V : Ω × Marks H C → ℝ}
    (hV : Bounded V) (hX : Bounded X)
    (hg : ∀ t, t.1 ∈ CodingDispersionSpec.Good Q H b c → X t ≤ a + a⁻¹ * V t)
    (hb : ∀ t, t.1 ∉ CodingDispersionSpec.Good Q H b c → X t ≤
      mass Q H C D b F (fun _ _ => 1) t + 1)
    (hun : ∀ g : Ω → ℝ, Bounded g →
      let O := fun t : Ω × Marks H C => originWeight H C D b (Q.z t.1) t.2
      let U := mass Q H C D b F (fun _ _ => 1)
      ((∫ t, g t.1 * O t ∂law Q H C D b) = ∫ y, g y ∂sampleLaw Q H b) ∧
      ((∫ t, g t.1 * (O t * U t) ∂law Q H C D b) = ∫ y, g y ∂sampleLaw Q H b)) :
    let G := (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ))
    let O := fun t : Ω × Marks H C => originWeight H C D b (Q.z t.1) t.2
    (∫ t, O t * X t ∂law Q H C D b) ≤
      a + a⁻¹ * (∫ t, G t.1 * O t * V t ∂law Q H C D b) + 2 * ε := by
  intro G O
  let U := mass Q H C D b F (fun _ _ => 1)
  let ν := law Q H C D b
  let μ := sampleLaw Q H b
  let N := (CodingDispersionSpec.Good Q H b c)ᶜ.indicator (fun _ => (1 : ℝ))
  letI : IsProbabilityMeasure ν := by unfold ν law; infer_instance
  have hG := Bounded.indicator (CodingDispersionSpec.Good Q H b c) (measurable_good Q H b c)
  have hN := Bounded.indicator (CodingDispersionSpec.Good Q H b c)ᶜ (measurable_good Q H b c).compl
  have hO : Bounded O := (origin_bounded b hθ hθ₁).comp
    ((Q.measurable_z.comp measurable_fst).prodMk measurable_snd)
  have hU : Bounded U := mass_bounded hθ hθ₁ hpost (fun _ => Bounded.const 1)
  have hGO : Bounded (fun t => G t.1 * O t) := (hG.comp measurable_fst).mul hO
  have hNO : Bounded (fun t => N t.1 * O t) := (hN.comp measurable_fst).mul hO
  have hbad : (∫ y, N y ∂μ) ≤ ε := by
    change (∫ y, (CodingDispersionSpec.Good Q H b c)ᶜ.indicator (fun _ => (1 : ℝ)) y ∂μ) ≤ ε
    have hm : MeasurableSet (CodingDispersionSpec.Good Q H b c)ᶜ := (measurable_good Q H b c).compl
    rw [integral_indicator_const _ hm, smul_eq_mul,
      mul_one, measureReal_def]
    simpa only [ENNReal.toReal_ofReal hε] using ENNReal.toReal_mono ENNReal.ofReal_ne_top bad
  have h₁ := (Bounded.const a).mul hGO
  have h₂ := (Bounded.const a⁻¹).mul (hGO.mul hV)
  have h₃ := hNO
  have h₄ : Bounded (fun t => N t.1 * (O t * U t)) := (hN.comp measurable_fst).mul (hO.mul hU)
  calc
    _ ≤ ∫ t, (a * (G t.1 * O t) + a⁻¹ * (G t.1 * O t * V t)) +
        N t.1 * O t + N t.1 * (O t * U t) ∂ν := by
      apply integral_mono ((hO.mul hX).integrable ν) (((h₁.add h₂).add h₃).add h₄ |>.integrable ν)
      intro t
      change O t * X t ≤ (a * (G t.1 * O t) + a⁻¹ * (G t.1 * O t * V t)) +
        N t.1 * O t + N t.1 * (O t * U t)
      have ho : 0 ≤ O t := (average_bounds hθ hθ₁ t.2 (originPrimes H C b (Q.z t.1))).1
      by_cases ht : t.1 ∈ CodingDispersionSpec.Good Q H b c
      · simp only [G,N,Set.indicator_of_mem ht, Set.indicator_of_notMem (show t.1 ∉ (CodingDispersionSpec.Good Q H b c)ᶜ from not_not.mpr ht),
          one_mul, zero_mul, add_zero]
        calc
          _ ≤ O t * (a + a⁻¹ * V t) := mul_le_mul_of_nonneg_left (hg t ht) ho
          _ = _ := by ring
      · simp only [G,N,Set.indicator_of_notMem ht, Set.indicator_of_mem (show t.1 ∈ (CodingDispersionSpec.Good Q H b c)ᶜ from ht),
          one_mul, zero_mul]
        calc
          _ ≤ O t * (U t + 1) := mul_le_mul_of_nonneg_left (hb t ht) ho
          _ = _ := by ring
    _ = a * (∫ y, G y ∂μ) + a⁻¹ * (∫ t, G t.1 * O t * V t ∂ν) +
        (∫ y, N y ∂μ) + (∫ y, N y ∂μ) := by
      rw [integral_add ((h₁.add h₂).add h₃ |>.integrable ν) (h₄.integrable ν),
        integral_add (h₁.add h₂ |>.integrable ν) (h₃.integrable ν),
        integral_add (h₁.integrable ν) (h₂.integrable ν),
        integral_const_mul, integral_const_mul, (hun G hG).1, (hun N hN).1, (hun N hN).2]
    _ ≤ _ := by
      have hg' : a * (∫ y, G y ∂μ) ≤ a := mul_le_of_le_one_right ha.le (good_bound Q c)
      change _ ≤ a + a⁻¹ * (∫ t, G t.1 * O t * V t ∂ν) + 2 * ε
      linarith

private theorem weight_second_eventually
    (F : Finset ℤ) (hF : 0 ∈ F) (C D : ℝ) (hD : 1 < D) (hCD : D + 20 < C)
    (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
      AdmissibleMultiplier H C b →
      let Q := P.toPrefixData
      let G := (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ))
      let O := fun t : Ω × Marks H C => originWeight H C D b (Q.z t.1) t.2
      let U := mass Q H C D b F (fun _ _ => 1)
      (∫ t, G t.1 * O t * (U t - 1)^2 ∂law Q H C D b) ≤ η := by
  obtain ⟨K,hK,hres⟩ := CodingOverlap.residueMoments F
  let v := D * (2 * ((F.erase 0).card : ℝ))
  have hsmall₁ := (eventually_power_small (1 - C + D) K (by linarith)).eventually
    (gt_mem_nhds (show 0 < η / 2 by positivity))
  have hsmall₂ := (exp_posterior_limit c v hc).eventually
    (gt_mem_nhds (show 0 < η / 2 by positivity))
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1,hsmall₁,hsmall₂,
    hres C D hD hCD, CodingOverlap.unbiasedWeights F hF C D hD hCD,
    CodingOverlap.markOverlap F hF C D hD hCD, CodingBins.validDraws C D hD hCD,
    CodingBins.separatedPrimes C D hD hCD ∅] with H hL hs₁ hs₂ hres hun hov hvalid hdis
  intro Ω _ P b hb Q G O U
  let L := logHeight H
  have hLp : 0 < L := by linarith
  let r := (markProbability H D)⁻¹
  have ht := markProbability_bounds hL (show 0 ≤ D by linarith)
  have hn := hvalid.2.2.1
  letI := sample_probability Q H b hn
  letI := marks_probability (C := C) ht.1 ht.2
  let ν := law Q H C D b
  let μ := sampleLaw Q H b
  letI : IsProbabilityMeasure ν := by unfold ν law; infer_instance
  let A := 1 + K * L ^ (1-C+D)
  let B := r ^ (2 * (F.erase 0).card)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := pow_nonneg (inv_nonneg.mpr ht.1.le) _
  have hbound := mixture_second (F := F) P hb hdis.1 hn ht.1 ht.2 c A B hA hB
    (fun _ _ _ => 1) (fun _ _ => Bounded.const _)
    (fun _ _ _ _ _ => rfl)
    (fun d hd e he => by
      simpa only [mul_one, one_mul] using
        marked_pair_bound (F := F) ht.1 ht.2 (Bounded.const (α := ProfiniteInt) 1)
          (fun _ => zero_le_one) (fun z => (hun b d hb hd z).1)
          (fun hne z => hov b d e hb hd he hne z) hA (fun _ => le_rfl)
          (fun hne => by simpa only [mul_one] using (hres b d e hb hd he hne).1))
  have hbound' : (∫ t, G t.1 * O t * U t ^ 2 ∂ν) ≤
       (A + B * Real.exp (-c * logLogHeight H ^ 2)) * ∫ y, G y ∂μ := by
    convert hbound using 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [pair_expansion (C := C) (D := D) (H := H) (b := b) Q F c t (fun _ _ _ => 1)]
    simp only [U, mass, mul_one, pow_two, rowMass, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    change G t.1 * O t * (rowMass Q H C D b F e t * rowMass Q H C D b F d t) =
      G t.1 * O t * (rowMass Q H C D b F d t * rowMass Q H C D b F e t)
    rw [mul_comm (rowMass Q H C D b F e t) (rowMass Q H C D b F d t)]
  have hG : Bounded G := Bounded.indicator _ (measurable_good Q H b c)
  have hO : Bounded O := (origin_bounded b ht.1 ht.2).comp
    ((Q.measurable_z.comp measurable_fst).prodMk measurable_snd)
  have hp := (CodingPosterior.posterior P H C b hb hdis.1 hn).1
  have hU : Bounded U := mass_bounded ht.1 ht.2 hp (fun _ => Bounded.const 1)
  have hGO : Bounded (fun t => G t.1 * O t) := (hG.comp measurable_fst).mul hO
  have hGOu : Bounded (fun t => G t.1 * (O t * U t)) := (hG.comp measurable_fst).mul (hO.mul hU)
  have hGOu₂ : Bounded (fun t => G t.1 * O t * U t ^ 2) := by
    simp only [pow_two]
    exact hGO.mul (hU.mul hU)
  have hfirst := weighted_first P hb hdis.1 hn ht.1 ht.2 hF (fun d hd => hun b d hb hd) hG
  have he : (∫ t, G t.1 * O t * (U t - 1)^2 ∂ν) =
      (∫ t, G t.1 * O t * U t ^ 2 ∂ν) - ∫ y, G y ∂μ := by
    calc
      _ = ∫ t, G t.1 * O t * U t ^ 2 - 2 * (G t.1 * (O t * U t)) + G t.1 * O t ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun t => by ring
      _ = _ := by
        rw [integral_add ((hGOu₂.sub ((Bounded.const 2).mul hGOu)).integrable ν) (hGO.integrable ν),
          integral_sub (hGOu₂.integrable ν) (((Bounded.const 2).mul hGOu).integrable ν),
          integral_const_mul, hfirst.1, hfirst.2]
        ring
  have hre : r = L ^ D := by
    change (L ^ (-D))⁻¹ = L ^ D
    rw [Real.rpow_neg hLp.le, inv_inv]
  have hr : B = L ^ v := by
    change r ^ (2 * (F.erase 0).card) = L ^ v
    rw [hre,
      ← Real.rpow_mul_natCast hLp.le]
    push_cast
    rfl
  rw [he]
  calc
    _ ≤ (K * L ^ (1-C+D) + B * Real.exp (-c * logLogHeight H ^ 2)) *
        ∫ y, G y ∂μ := by dsimp [A] at hbound'; linarith
    _ ≤ _ := by
      apply (mul_le_of_le_one_right (by positivity) (good_bound Q c)).trans
      rw [hr]
      change K * L ^ (1-C+D) < η / 2 at hs₁
      change L ^ v * Real.exp (-c * logLogHeight H ^ 2) < η / 2 at hs₂
      linarith

theorem weightMixing : weightMixingStatement := by
  intro F hF C D hD hCD ε hε
  let a := ε / 4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨c,hc,hdisp⟩ := CodingDispersion.dispersion
  filter_upwards [weight_second_eventually F hF C D hD hCD c (a*a) hc (mul_pos ha ha),
    hdisp D C hD hCD a ha, logHeight_atTop.eventually_gt_atTop 1,
    CodingOverlap.unbiasedWeights F hF C D hD hCD, CodingBins.validDraws C D hD hCD,
    CodingBins.separatedPrimes C D hD hCD ∅] with H hs hdisp hL hun hv hd
  intro Ω _ P b hb
  let Q := P.toPrefixData
  let U := mass Q H C D b F (fun _ _ => 1)
  have hn := hv.2.2.1
  have ht := markProbability_bounds hL (show 0 ≤ D by linarith)
  letI := sample_probability Q H b hn
  letI := marks_probability (C := C) ht.1 ht.2
  have hp := (CodingPosterior.posterior P H C b hb hd.1 hn).1
  have hu : Bounded U := mass_bounded ht.1 ht.2 hp (fun _ => Bounded.const 1)
  have hv : Bounded (fun t => (U t - 1)^2) := by
    simp only [pow_two]
    exact (hu.sub (Bounded.const 1)).mul (hu.sub (Bounded.const 1))
  refine (good_bad_bound (F := F) Q ha ha.le ht.1 ht.2 hp (hdisp P b hb) hv
    (X := fun t => |U t - 1|) (hu.sub (Bounded.const 1)).abs
    (fun _ _ => elementary_young ha)
    (fun t _ => ?_)
    (fun _ hg => weighted_first P hb hd.1 hn ht.1 ht.2 hF (fun d hd => hun b d hb hd) hg)).trans ?_
  · exact (abs_sub _ _).trans_eq (by
      rw [abs_one, abs_of_nonneg]
      exact Finset.sum_nonneg fun d _ => mul_nonneg
        (rowMass_nonneg (Q := Q) (b := b) (F := F) ht.1 ht.2 d t) zero_le_one)
  · have h := mul_le_mul_of_nonneg_left (hs P b hb) (inv_nonneg.mpr ha.le)
    rw [show a⁻¹ * (a*a) = a by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]] at h
    change a + _ + 2*a ≤ ε
    dsimp [a] at *
    linarith

theorem adaptiveMixing : adaptiveMixingStatement := by
  intro F hF h hh C D hD hCD ε hε
  let a := ε / 4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨c,hc,hdisp⟩ := CodingDispersion.dispersion
  have hsecond := adaptiveSecondMoment F hF h hh C D hD hCD c (a*a) hc (mul_pos ha ha)
  filter_upwards [hsecond, hdisp D C hD hCD a ha, logHeight_atTop.eventually_gt_atTop 1,
    CodingOverlap.unbiasedWeights F hF C D hD hCD, CodingBins.validDraws C D hD hCD,
    CodingBins.separatedPrimes C D hD hCD ∅] with H hs hdisp hL hun hv hd
  intro Ω _ P b hb
  let Q := P.toPrefixData
  let L := logHeight H
  let S (t : Ω × Marks H C) :=
    ∑ p ∈ eligiblePrimes H C b, (mass Q H C D b F (fun d z =>
      if p ∈ CodingHitsSpec.hitPrimes H C b d z h then 1 else 0) t) ^ 2
  have hn := hv.2.2.1
  have ht := markProbability_bounds hL (show 0 ≤ D by linarith)
  letI := sample_probability Q H b hn
  letI := marks_probability (C := C) ht.1 ht.2
  have hp := (CodingPosterior.posterior P H C b hb hd.1 hn).1
  have hS : Bounded S := Bounded.sum _ fun p _ => by
    have hm := mass_bounded (Q := Q) (C := C) (b := b) (F := F) ht.1 ht.2 hp
      (fun d => test_hit_bounded (b := b) d h p)
    simp only [pow_two]
    exact hm.mul hm
  let V (t : Ω × Marks H C) := L ^ 2 * S t
  have hV : Bounded V := (Bounded.const _).mul hS
  have hS0 t : 0 ≤ S t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (good_bad_bound (F := F) Q ha ha.le ht.1 ht.2 hp (hdisp P b hb) hV
    (X := adaptiveMass Q H C D b F h)
    (adaptive_bounded (Q := Q) (b := b) (F := F) ht.1 ht.2 hp h)
    (fun t _ => ?_) (fun t _ => le_add_of_nonneg_right zero_le_one |>.trans' (adaptive_bounds ht.1 ht.2 h t).1.2)
    (fun _ hg => weighted_first P hb hd.1 hn ht.1 ht.2 hF (fun d hd => hun b d hb hd) hg)).trans ?_
  · refine (adaptive_bounds ht.1 ht.2 h t).2.trans ?_
    have hy := elementary_young (x := L * √(S t)) ha
    rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt (hS0 t)] at hy
    exact hy
  · have hLp : 0 < L := by linarith
    have hpow : L ^ 2 * L ^ (-2 : ℝ) = 1 := by
      rw [Real.rpow_neg hLp.le, Real.rpow_two, mul_inv_cancel₀ (pow_ne_zero _ hLp.ne')]
    have hs' := mul_le_mul_of_nonneg_left (hs P b hb) (sq_nonneg L)
    change L ^ 2 * _ ≤ L ^ 2 * ((a*a) * L ^ (-2:ℝ)) at hs'
    rw [mul_left_comm, hpow, mul_one] at hs'
    have he :
        (∫ t, (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ)) t.1 *
          originWeight H C D b (Q.z t.1) t.2 * V t ∂law Q H C D b) =
        L ^ 2 * (∫ t, (CodingDispersionSpec.Good Q H b c).indicator (fun _ => (1 : ℝ)) t.1 *
          originWeight H C D b (Q.z t.1) t.2 * S t ∂law Q H C D b) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by dsimp only [V]; ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left hs' (inv_nonneg.mpr ha.le)
    rw [show a⁻¹ * (a*a) = a by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]] at h
    dsimp [a] at *
    linarith

end
end OrdinaryV89.CodingMixing
