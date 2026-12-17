import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointPartitions
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LargeFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedResidual
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology BigOperators BoundedContinuousFunction

namespace ComplexShiftLimits.JointPartitions

open JointPartitionsSpec ShiftSpec NoiseSpec LargeFactorsSpec
open ShiftLimits.ListsSpec ShiftLimits.BinLawsSpec ShiftLimits.BinIntensitySpec

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev windowLaw := @JointPartitionsSpec.windowLaw
abbrev independentWindow := @JointPartitionsSpec.independentWindow

open private cutoff_tendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LargeFactors
open private mem_largePrimes from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity
open private reciprocalMass_largePrimes_bounded
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists
open private mean_eq_integral from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.FiniteCounts

private theorem eventually_stepPhase_prime_eq_one {K : PartSize → Circle}
    (hK : IsIntervalStepMark K) (p : ℕ) (hp : p.Prime) :
    ∀ᶠ N : Positive in atTop, stepPhase K N p = 1 := by
  obtain ⟨d, hd, hmark⟩ := hK.2
  have hlog : Tendsto (fun N : Positive => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp cutoff_tendsto)
  have hpce : Tendsto (fun N : Positive => piece N p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  filter_upwards [hpce.eventually (gt_mem_nhds hd)] with N hN
  change piece N p < d at hN
  unfold LargeFactorsSpec.stepPhase
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
  split
  · unfold NoiseSpec.extendMark
    split
    · exact hmark _ hN.le
    · rfl
  · rfl

private theorem stepPhase_prime_distance {K : PartSize → Circle}
    (hK : IsIntervalStepMark K) :
    ∃ C : ℝ, ∀ N : Positive, delta N (stepPhase K N) 1 ≤ C := by
  classical
  obtain ⟨d, hd, hmark⟩ := hK.2
  let ε := min d (1 / 2)
  have hε : 0 < ε := lt_min hd (by norm_num)
  have hε₁ : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C, hC⟩ := reciprocalMass_largePrimes_bounded hε hε₁
  refine ⟨4 * C, fun N => ?_⟩
  calc
    _ ≤ ∑ p ∈ ((Finset.Icc 1 (N : ℕ)).filter Nat.Prime),
        if p ∈ largePrimes ε N then 4 * (p : ℝ)⁻¹ else 0 := by
      change (∑ p ∈ (Finset.Icc 1 (N : ℕ)).filter Nat.Prime, ‖(stepPhase K N p : ℂ) - ((1 : ShiftLimits.Phase) p : ℂ)‖ ^ 2 / (p : ℝ)) ≤ _
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpN, hpp⟩ := Finset.mem_filter.mp hp
      rw [ShiftLimits.Phase.one_eval, Circle.coe_one]
      by_cases hlarge : p ∈ largePrimes ε N
      · rw [ite_eq_left hlarge, ← div_eq_mul_inv]
        have hb : ‖((stepPhase K N p : Circle) : ℂ) - (1 : ℂ)‖ ≤ 2 := by
          simpa [one_add_one_eq_two] using norm_sub_le ((stepPhase K N p : Circle) : ℂ) (1 : ℂ)
        gcongr
        nlinarith [norm_nonneg (((stepPhase K N p : Circle) : ℂ) - (1 : ℂ))]
      · rw [ite_eq_right hlarge]
        have hsmall : piece N p ≤ ε := le_of_not_gt
          (fun h => hlarge (mem_largePrimes.mpr ⟨(Finset.mem_Icc.mp hpN).2, hpp, h⟩))
        have hone : stepPhase K N p = 1 := by
          unfold LargeFactorsSpec.stepPhase
          rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hpp,
            ite_eq_left (Finset.mem_Icc.mp hpN).2]
          unfold NoiseSpec.extendMark
          split
          · exact hmark _ (hsmall.trans (min_le_left _ _))
          · rfl
        simp [hone]
    _ = 4 * ShiftLimits.MarksSpec.reciprocalPrimeMass (largePrimes ε N) := by
      rw [ShiftLimits.MarksSpec.reciprocalPrimeMass, Finset.sum_ite_mem, Finset.mul_sum]
      simp only [one_div]
      congr 1
      apply Finset.inter_eq_right.mpr
      intro p hp
      obtain ⟨hpN, hpp, _⟩ := mem_largePrimes.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, hpN⟩, hpp⟩
    _ ≤ 4 * C := mul_le_mul_of_nonneg_left (hC N) (by norm_num)

theorem scalarStepIid : scalarStepIidStatement := by
  intro K hK
  apply Filter.tendsto_of_seq_tendsto
  intro N hN
  have hNat := cutoff_tendsto.comp hN
  obtain ⟨C, hC⟩ := stepPhase_prime_distance hK
  have hext (j : ℕ) :
      ShiftSpec.extend (fun n : Positive => (stepPhase K ∘ N) j (n : ℕ)) =
        (stepPhase K (N j)).circleExtend :=
    ComplexShiftLimits.phaseExtension (stepPhase K (N j))
  have hmarg (j : ℕ) :
      ShiftLimits.ProcessSpec.marginal 0 (ShiftSpec.empiricalLaw
        (ShiftSpec.extend (fun n : Positive => (stepPhase K ∘ N) j (n : ℕ))) (N j)) =
      siteLaw (fun M m => (stepPhase K M).circleExtend m) (N j) 0 := by
    rw [hext]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ShiftLimits.ProcessSpec.marginal, ShiftLimits.ProcessSpec.empiricalLaw,
      LargeFactorsSpec.siteLaw, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_pi_apply 0) Measurable.of_discrete]
    rfl
  have hm := ((LargeFactors.stepPhaseLimit K hK 0).comp hN).congr fun j => (hmarg j).symm
  have ht := (MixedResidual.shiftLimitOfMarginal (stepPhase K ∘ N) N
    (stepNoiseLaw K) hNat
    (fun p hp => tendsto_const_nhds.congr'
      ((hN.eventually (eventually_stepPhase_prime_eq_one hK p hp)).mono
        (fun j hj => hj.symm)))
    ⟨C, fun j => hC (N j)⟩ hm).2
  exact ht.congr fun j => congrArg (fun a => ShiftSpec.empiricalLaw a (N j)) (hext j)

private theorem integral_prefix_complex (N : Positive) (f : ℕ → ℂ) :
    (∫ n, f n ∂(ShiftSpec.uniformPrefix N : Measure ℕ)) =
      (∑ n ∈ Finset.Icc 1 (N : ℕ), f n) / (N : ℂ) := (mean_eq_integral N f).symm

private theorem stepMeanLimit {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    Tendsto (fun N : Positive => (∑ n ∈ Finset.Icc 1 (N : ℕ),
      (stepPhase K N n : ℂ)) / (N : ℂ)) atTop
      (𝓝 (∫ z : Circle, (z : ℂ) ∂(stepNoiseLaw K : Measure Circle))) := by
  let f : Circle →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (LargeFactors.stepPhaseLimit K hK 0) f
  refine ht.congr fun N => ?_
  change (∫ z : Circle, (z : ℂ) ∂(siteLaw (fun M m => (stepPhase K M).circleExtend m) N 0 :
    Measure Circle)) = _
  rw [LargeFactorsSpec.siteLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (f := fun z : Circle => (z : ℂ)) Measurable.of_discrete.aemeasurable
    (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).aestronglyMeasurable,
    ← integral_prefix_complex]
  simp [ShiftLimits.Phase.circleExtend]

private theorem mixedStepAverage {ι : Type*} [Fintype ι] (h : ι → ℤ)
    (hinj : Function.Injective h) (K : ι → PartSize → Circle)
    (hK : ∀ i, IsIntervalStepMark (K i)) :
    Tendsto (fun N : Positive => ∫ n, ∏ i, ((stepPhase (K i) N).circleExtend ((n : ℤ) + h i) : ℂ)
      ∂(ShiftSpec.uniformPrefix N : Measure ℕ)) atTop
      (𝓝 (∏ i, ∫ z : Circle, (z : ℂ) ∂(stepNoiseLaw (K i) : Measure Circle))) := by
  classical
  let e := (Fintype.equivFin ι).symm
  apply Filter.tendsto_of_seq_tendsto
  intro N hN
  have hNat := cutoff_tendsto.comp hN
  have hd := MixedResidual.factorization (fun j => (N j : ℕ))
    (fun j i => stepPhase (K (e i)) (N j)) (h ∘ e)
    (fun j => (N j).property) hNat (hinj.comp e.injective)
    (fun i p hp => tendsto_const_nhds.congr'
      ((hN.eventually (eventually_stepPhase_prime_eq_one (hK (e i)) p hp)).mono
        (fun j hj => hj.symm)))
    (fun i => let ⟨C, hC⟩ := stepPhase_prime_distance (hK (e i))
      ⟨C, fun j => hC (N j)⟩)
  have hm := tendsto_finsetProd Finset.univ fun i _ => (stepMeanLimit (hK (e i))).comp hN
  have ht := hd.add hm
  simp only [Function.comp_apply, zero_add, sub_add_cancel] at ht
  have ep (f : ι → ℂ) : (∏ i, f (e i)) = ∏ i, f i := Equiv.prod_comp e f
  have he₁ (j n : ℕ) :
      (∏ i, ((stepPhase (K (e i)) (N j)).circleExtend ((n : ℤ) + h (e i)) : ℂ)) =
        ∏ i, ((stepPhase (K i) (N j)).circleExtend ((n : ℤ) + h i) : ℂ) :=
    ep (fun i => ((stepPhase (K i) (N j)).circleExtend ((n : ℤ) + h i) : ℂ))
  have he₂ :
      (∏ i, ∫ z : Circle, (z : ℂ) ∂(stepNoiseLaw (K (e i)) : Measure Circle)) =
        ∏ i, ∫ z : Circle, (z : ℂ) ∂(stepNoiseLaw (K i) : Measure Circle) :=
    ep (fun i => ∫ z : Circle, (z : ℂ) ∂(stepNoiseLaw (K i) : Measure Circle))
  simp only [he₁, he₂] at ht
  refine ht.congr fun j => ?_
  exact (integral_prefix_complex (N j) _).symm

private def character {l : ℕ} (H : Finset (Fin l)) (a : Fin l → ℤ) :
    Torus l →* Circle where
  toFun z := ∏ i ∈ H, z i ^ a i
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow, Finset.prod_mul_distrib]

private theorem character_continuous {l : ℕ} (H : Finset (Fin l)) (a : Fin l → ℤ) :
    Continuous (character H a) :=
  continuous_finsetProd H fun i _ => (continuous_apply i).zpow (a i)

private theorem step_comp {E F : Type*} [CommMonoid E] [CommMonoid F]
    (χ : E →* F) {K : PartSize → E} (hK : IsIntervalStepMark K) :
    IsIntervalStepMark (χ ∘ K) := by
  obtain ⟨cuts, hcuts⟩ := hK.1
  obtain ⟨d, hd, hsmall⟩ := hK.2
  exact ⟨⟨cuts, fun x y h => congrArg χ (hcuts x y h)⟩,
    ⟨d, hd, fun x hx => by simp [Function.comp_apply, hsmall x hx]⟩⟩

private theorem extendMark_comp {E F : Type*} [CommMonoid E] [CommMonoid F]
    (χ : E →* F) (K : PartSize → E) (x : ℝ) :
    NoiseSpec.extendMark (χ ∘ K) x = χ (NoiseSpec.extendMark K x) := by
  unfold NoiseSpec.extendMark
  split <;> simp

private theorem stepNoiseLaw_comp {l : ℕ} (χ : Torus l →* Circle) (hχ : Continuous χ)
    {K : PartSize → Torus l} (hK : IsIntervalStepMark K) :
    stepNoiseLaw (χ ∘ K) = (stepNoiseLaw K).map χ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [NoiseSpec.stepNoiseLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hχ.measurable (measurableStepProduct hK)]
  congr 1
  funext a
  simp only [NoiseSpec.stepProduct, Function.comp_apply]
  rw [MonoidHom.map_finprod χ (finiteStepSupport hK a)]
  apply finprod_congr
  intro i
  exact extendMark_comp χ K (a i)

private theorem stepPhase_character {l : ℕ} (H : Finset (Fin l)) (a : Fin l → ℤ)
    (K : PartSize → Torus l) (N : Positive) (m : ℤ) :
    (stepPhase (character H a ∘ K) N).circleExtend m =
      character H a (fun i => (stepPhase (fun x => K x i) N).circleExtend m) := by
  classical
  let u : ShiftLimits.Phase := ∏ i ∈ H, stepPhase (fun x => K x i) N ^ a i
  have he : stepPhase (character H a ∘ K) N = u := by
    apply ShiftLimits.Phase.ext_on_primes
    intro p hp
    have eprod (S : Finset (Fin l)) :
        (∏ i ∈ S, stepPhase (fun x => K x i) N ^ a i : ShiftLimits.Phase) p =
          ∏ i ∈ S, stepPhase (fun x => K x i) N p ^ a i := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => simp [hi, ShiftLimits.Phase.mul_eval]
    change stepPhase (character H a ∘ K) N p = u p
    rw [show u p = _ from eprod H]
    simp only [LargeFactorsSpec.stepPhase, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
    split_ifs with hpN
    · rw [extendMark_comp]
      unfold character NoiseSpec.extendMark
      split <;> simp
    · simp
  rw [he]
  change u m.toNat = _
  unfold u character
  induction H using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, ShiftLimits.Phase.mul_eval, ShiftLimits.Phase.circleExtend]

set_option maxHeartbeats 600000 in
theorem vectorStepIid : vectorStepIidStatement := by
  classical
  intro l K hK
  let row (N : Positive) : Path (Torus l) :=
    fun m i => (stepPhase (fun x => K x i) N).circleExtend m
  let μ (N : Positive) := ShiftSpec.empiricalLaw (row N) N
  let ν := ShiftLimits.ProcessSpec.iid (stepNoiseLaw K)
  let flatten (x : Path (Torus l)) (p : ℤ × Fin l) := x p.1 p.2
  let nest (x : (ℤ × Fin l) → Circle) (h : ℤ) (i : Fin l) := x (h, i)
  have hf : Continuous flatten := continuous_pi fun p =>
    (continuous_apply p.2).comp (continuous_apply p.1)
  have hn : Continuous nest := continuous_pi fun h => continuous_pi fun i =>
    continuous_apply (h, i)
  have hmap : Tendsto (fun N => (μ N).map flatten) atTop (𝓝 (ν.map flatten)) := by
    apply Filter.tendsto_of_seq_tendsto
    intro N hN
    apply (ShiftLimits.torusLaw_weakConverges_iff_moments _ _).mpr
    intro S a
    let T := S.image Prod.fst
    let H (h : ℤ) : Finset (Fin l) := (S.filter fun p => p.1 = h).image Prod.snd
    let χ (h : ℤ) := character (H h) (fun i => a (h, i))
    let L (h : ℤ) := χ h ∘ K
    have hL (h : ℤ) : IsIntervalStepMark (L h) := step_comp _ hK
    have splitProduct (x : Path (Torus l)) :
        ShiftLimits.MomentsSpec.circleMonomial S a (flatten x) =
          ∏ h ∈ T, (χ h (x h) : ℂ) := by
      unfold ShiftLimits.MomentsSpec.circleMonomial
      rw [← Finset.prod_fiberwise_of_maps_to
        (t := T) (g := Prod.fst) (fun p hp => Finset.mem_image_of_mem _ hp)]
      apply Finset.prod_congr rfl
      intro h _
      simp only [χ, character, MonoidHom.coe_mk, OneHom.coe_mk]
      change _ = Circle.coeHom (∏ i ∈ H h, x h i ^ a (h, i))
      rw [map_prod]
      simp only [show ∀ z : Circle, Circle.coeHom z = (z : ℂ) from fun _ => rfl,
        Circle.coe_zpow]
      unfold H
      rw [Finset.prod_image]
      · apply Finset.prod_congr rfl
        rintro ⟨h', i⟩ hp
        have he : h' = h := (Finset.mem_filter.mp hp).2
        subst h'
        rfl
      · rintro ⟨h₁, i₁⟩ hp ⟨h₂, i₂⟩ hq hi
        simp only at hi
        have h₁e := (Finset.mem_filter.mp hp).2
        have h₂e := (Finset.mem_filter.mp hq).2
        simp_all
    have hmark (h : ℤ) :
        (∫ z : Circle, (z : ℂ) ∂(stepNoiseLaw (L h) : Measure Circle)) =
          ∫ z : Torus l, (χ h z : ℂ) ∂(stepNoiseLaw K : Measure (Torus l)) := by
      have hc := character_continuous (H h) (fun i => a (h, i))
      rw [stepNoiseLaw_comp (χ h) hc hK, ProbabilityMeasure.toMeasure_map,
        integral_map (f := fun z : Circle => (z : ℂ)) hc.measurable.aemeasurable
          (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).aestronglyMeasurable]
    have hM (ρ : ProcessLaw (Torus l)) :
        ShiftLimits.TorusTestsSpec.moment (ρ.map flatten) S a =
          ∫ x, ∏ h ∈ T, (χ h (x h) : ℂ) ∂(ρ : Measure (Path (Torus l))) := by
      unfold ShiftLimits.TorusTestsSpec.moment
      rw [ProbabilityMeasure.toMeasure_map, integral_map hf.measurable.aemeasurable]
      · simp only [splitProduct]
      · exact (continuous_finsetProd S fun p _ =>
          by
            change Continuous (fun x : (ℤ × Fin l) → Circle => ((x p ^ a p : Circle) : ℂ))
            exact (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).comp
              ((continuous_apply (A := fun _ : ℤ × Fin l => Circle) p).zpow (a p))).aestronglyMeasurable
    have hμ (M : Positive) :
        ShiftLimits.TorusTestsSpec.moment ((μ M).map flatten) S a =
          ∫ n, ∏ h ∈ T, ((stepPhase (L h) M).circleExtend ((n : ℤ) + h) : ℂ)
            ∂(ShiftSpec.uniformPrefix M : Measure ℕ) := by
      rw [hM, show μ M = ShiftSpec.empiricalLaw (row M) M from rfl]
      change (∫ x : Path (Torus l), ∏ h ∈ T, (χ h (x h) : ℂ)
        ∂(((ShiftSpec.uniformPrefix M).map (ShiftLimits.ProcessSpec.shiftedRow (row M)) :
          ProbabilityMeasure (Path (Torus l))) : Measure (Path (Torus l)))) = _
      rw [ProbabilityMeasure.toMeasure_map, integral_map
        Measurable.of_discrete.aemeasurable]
      · simp only [row, ShiftLimits.ProcessSpec.shiftedRow, L, χ, stepPhase_character]
      · exact (continuous_finsetProd T fun h _ =>
          continuous_subtype_val.comp ((character_continuous _ _).comp
            (continuous_apply h))).aestronglyMeasurable
    have hν : ShiftLimits.TorusTestsSpec.moment (ν.map flatten) S a =
        ∏ h ∈ T, ∫ z : Circle, (z : ℂ) ∂(stepNoiseLaw (L h) : Measure Circle) := by
      rw [hM]
      simp_rw [← Finset.prod_coe_sort T, hmark]
      change (∫ x, (∏ h : T, (χ h (x h) : ℂ)) ∂Measure.infinitePi
        (fun _ : ℤ => (stepNoiseLaw K : Measure (Torus l)))) = _
      let f (x : T → Torus l) : ℂ := ∏ h : T, (χ h (x h) : ℂ)
      have hcont : Continuous f := continuous_finsetProd Finset.univ fun h _ =>
        continuous_subtype_val.comp ((character_continuous _ _).comp (continuous_apply h))
      change (∫ x, f (T.restrict x) ∂Measure.infinitePi
        (fun _ : ℤ => (stepNoiseLaw K : Measure (Torus l)))) = _
      rw [integral_restrict_infinitePi (X := fun _ : ℤ => Torus l) (s := T) (f := f) (fun _ => (stepNoiseLaw K : Measure (Torus l))) hcont.aestronglyMeasurable]
      exact integral_fintype_prod_eq_prod (𝕜 := ℂ)
        (fun h : T => fun z : Torus l => (χ h z : ℂ))
        (μ := fun _ => (stepNoiseLaw K : Measure (Torus l)))
    change Tendsto (fun j => ShiftLimits.TorusTestsSpec.moment ((μ (N j)).map flatten) S a)
      atTop (𝓝 (ShiftLimits.TorusTestsSpec.moment (ν.map flatten) S a))
    have ht := mixedStepAverage (fun h : T => (h : ℤ)) Subtype.val_injective
      (fun h => L h) (fun h => hL h)
    have hp (M : Positive) (n : ℕ) :
        (∏ h : T, ((stepPhase (L h) M).circleExtend ((n : ℤ) + h) : ℂ)) =
          ∏ h ∈ T, ((stepPhase (L h) M).circleExtend ((n : ℤ) + h) : ℂ) :=
      Finset.prod_coe_sort T (fun h => ((stepPhase (L h) M).circleExtend ((n : ℤ) + h) : ℂ))
    have hq := Finset.prod_coe_sort T
      (fun h => ∫ z : Circle, (z : ℂ) ∂(stepNoiseLaw (L h) : Measure Circle))
    rw [hν, ← hq]
    refine (ht.comp hN).congr fun j => ?_
    rw [hμ]
    exact integral_congr_ae (Eventually.of_forall (hp (N j)))
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmap hn
  have hback (ρ : ProcessLaw (Torus l)) : (ρ.map flatten).map nest = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hn.measurable hf.measurable]
    exact Measure.map_id
  simpa only [hback] using ht


open scoped ENNReal NNReal
open private measurable_stickBinCounts
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws
open ShiftLimits.MarksSpec
open private BadSite badSite_tendsto stickBinCounts_prime
  goodList_primeFactorLengthsAt GoodList GoodList.entry_le_one lawDist_le
  markedBins_converge primeBins binLimit countVector_primeBins ae_goodList
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists
open private distinct_counts event_translate_bound
  cutoff_error baseCounts baseLaw pred_tendsto
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LargeFactors
open private ties_mass_tendsto_zero no_ties_agree
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionCounts

private def zeroMarks {N : ℕ → Positive} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    MarkData N 0 where
  marks := fun _ _ => 0
  covariance := 0
  cutoff_tendsto := hN
  max_norm_tendsto := by
    simp [maxPrimeMarkNorm, show ∀ s : Finset ℕ, s.sup (fun _ => (0 : ℝ≥0)) = 0 from
      fun s => Finset.sup_bot s]
  second_moment_tendsto := fun i => Fin.elim0 i

private def sites {k : ℕ} (h : Fin k → ℤ) : Finset ℤ :=
  Finset.univ.image h

private def siteEquiv {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h) :
    Fin k ≃ sites h :=
  Equiv.ofBijective (fun i => ⟨h i, Finset.mem_image_of_mem h (Finset.mem_univ i)⟩)
    ⟨fun _ _ he => hh (congrArg Subtype.val he),
     fun j => let ⟨i, _, hj⟩ := Finset.mem_image.mp j.property
       ⟨i, Subtype.ext hj⟩⟩

private theorem siteEquiv_val {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h)
    (i : Fin k) : ((siteEquiv h hh i : sites h) : ℤ) = h i := rfl

private theorem map_window {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {k : ℕ} {h : Fin k → ℤ} (hh : Function.Injective h)
    (f : A → B) (hf : Measurable f) (ν : ProbabilityMeasure A) :
    ProbabilityMeasure.map
      (⟨Measure.pi (fun _ : sites h => (ν : Measure A)), inferInstance⟩ :
        ProbabilityMeasure (sites h → A)) (fun x i => f (x (siteEquiv h hh i))) =
      independentWindow k (ν.map f) := by
  let e := siteEquiv h hh
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun x i => f (x (e i))) (Measure.pi
    (fun _ : sites h => (ν : Measure A))) = Measure.infinitePi (fun _ => (ν.map f : Measure B))
  rw [← Measure.infinitePi_eq_pi, show (fun (x : sites h → A) (i : Fin k) => f (x (e i))) =
    (fun x i => f (x i)) ∘ (MeasurableEquiv.piCongrLeft (fun _ => A) e.symm) by
      funext x i
      have hx := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => A) x (e i)
      simpa only [Equiv.symm_apply_apply, Function.comp_apply] using (congrArg f hx).symm]
  have hprod : Measurable (fun (x : Fin k → A) (i : Fin k) => f (x i)) :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  have hreindex := Measure.infinitePi_map_piCongrLeft (fun _ : Fin k => (ν : Measure A)) e.symm
  rw [← Measure.map_map hprod (MeasurableEquiv.piCongrLeft (fun _ => A) e.symm).measurable,
    hreindex, Measure.infinitePi_map_pi _ (fun _ => hf)]
  rfl

private theorem finiteEvents_tendsto {k : ℕ} {N : ℕ → Positive}
    (S : Fin k → ℕ → Set ℕ)
    (hS : ∀ i, Tendsto (fun j => (ShiftSpec.uniformPrefix (N j) : Measure ℕ) (S i j))
      atTop (𝓝 0)) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j) : Measure ℕ) (⋃ i, S i j))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun j => ∑ i, (ShiftSpec.uniformPrefix (N j) : Measure ℕ) (S i j))
    ?_ (fun _ => bot_le) fun j => ?_
  · simpa using tendsto_finsetSum Finset.univ (fun i _ => hS i)
  · simpa only [tsum_fintype] using
      measure_iUnion_le (μ := (ShiftSpec.uniformPrefix (N j) : Measure ℕ)) (fun i => S i j)

private theorem finiteWindowBad {k : ℕ} (h : Fin k → ℤ)
    {N : ℕ → Positive} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j) : Measure ℕ)
      (⋃ i, {n | BadSite δ (N j) ((n : ℤ) + h i)})) atTop (𝓝 0) :=
  finiteEvents_tendsto (fun i j => {n | BadSite δ (N j) ((n : ℤ) + h i)})
    (fun i => badSite_tendsto hN hδ hδ₁ (h i))

private theorem mapLimit_of_agree {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {N : ℕ → Positive} {F G : ℕ → ℕ → E} {S : ℕ → Set ℕ}
    {ν : ProbabilityMeasure E}
    (hG : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (G j)) atTop (𝓝 ν))
    (hS : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j) : Measure ℕ) (S j)) atTop (𝓝 0))
    (hFG : ∀ᶠ j in atTop, ∀ n ∉ S j, F j n = G j n) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (F j)) atTop (𝓝 ν) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  apply e.isInducing.tendsto_nhds_iff.mpr
  refine (e.continuous.continuousAt.tendsto.comp hG).congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((ENNReal.tendsto_toReal (by simp)).comp hS)
  filter_upwards [hFG] with j h
  let μ := ShiftSpec.uniformPrefix (N j)
  have hdist := lawDist_le μ (measurable_of_countable (G j)) (measurable_of_countable (F j))
    (S := S j) (a := 0) (b := (μ : Measure ℕ).real (S j)) le_rfl
    (Eventually.of_forall fun n hn => by rw [h n hn, dist_self])
    (by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  change levyProkhorovDist (μ.map (G j) : Measure E) (μ.map (F j) : Measure E) ≤ _
  simpa only [Function.comp_apply, measureReal_def, μ, max_eq_right ENNReal.toReal_nonneg] using hdist

private theorem map_pair_window {A : Type*} [MeasurableSpace A] {k : ℕ} {h : Fin k → ℤ}
    (hh : Function.Injective h) (ν : ProbabilityMeasure A) :
    ProbabilityMeasure.map (⟨Measure.pi (fun _ : sites h => (ν : Measure A).prod
      (markGaussian (0 : MarkCovariance 0) : Measure (MarkVector 0))), inferInstance⟩ :
      ProbabilityMeasure (sites h → A × MarkVector 0))
      (fun x i => (x (siteEquiv h hh i)).1) = independentWindow k ν := by
  let η : ProbabilityMeasure (A × MarkVector 0) :=
    ⟨(ν : Measure A).prod (markGaussian (0 : MarkCovariance 0) : Measure (MarkVector 0)),
      inferInstance⟩
  have hm : η.map Prod.fst = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map Prod.fst ((ν : Measure A).prod _) = _
    simp
  exact (map_window hh Prod.fst measurable_fst η).trans (congrArg (independentWindow k) hm)

/-- The zero-dimensional Gaussian mark leaves the prime count vector unchanged.
The upstream count convergence theorem checks the residual conditions on the
Fourier phases of the bins and applies mixed factorization at the chosen sites. -/
private theorem countWindows {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h)
    (b : Bool) {δ : ℝ} {r : ℕ} {B : Fin r → Set ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hB : IsBinning δ B) :
    Tendsto (fun N => windowLaw (fun M m => stickBinCounts B (factorLengths b M m.toNat))
      N h) atTop (𝓝 (independentWindow k (binLimit B))) := by
  classical
  apply Filter.tendsto_of_seq_tendsto
  intro N hN
  have hNat := cutoff_tendsto.comp hN
  let proj (x : sites h → PrimeCountVector r × MarkVector 0) (i : Fin k) :=
    (x (siteEquiv h hh i)).1
  have hp : Continuous proj := continuous_pi fun i =>
    continuous_fst.comp (continuous_apply (siteEquiv h hh i))
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (markedBins_converge (zeroMarks hNat) hδ hδ₁ hB (sites h) (fun _ _ => 0)) hp
  have hlim : (ShiftLimits.FiniteCountsSpec.limitLaw (sites h) (binLimit B) (zeroMarks hNat).covariance).map
      proj = independentWindow k (binLimit B) := map_pair_window hh _
  rw [hlim] at ht
  let F (j n : ℕ) (i : Fin k) :=
    stickBinCounts B (factorLengths b (N j) ((n : ℤ) + h i).toNat)
  let G (j n : ℕ) (i : Fin k) :=
    extendObservation (N j) (ShiftLimits.MarksSpec.countVector (primeBins δ B (N j))) (fun _ => 0)
      ((n : ℤ) + h i)
  have hg j : ((ShiftLimits.FiniteCountsSpec.finiteLaw (N j) (primeBins δ B (N j))
      ((zeroMarks hNat).marks j) (fun _ => 0) (sites h)).map proj) =
      (ShiftSpec.uniformPrefix (N j)).map (G j) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ShiftLimits.FiniteCountsSpec.finiteLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hp.measurable Measurable.of_discrete]
    congr 1
    funext n i
    simp only [Function.comp_apply, proj, G, siteEquiv_val, ShiftLimits.ProcessSpec.finiteProjection,
      ShiftLimits.MarksSpec.shiftedCountMarks, ShiftLimits.ProcessSpec.shiftedRow,
      ShiftLimits.MarksSpec.extendObservation]
    split <;> rfl
  have htG : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (G j)) atTop
      (𝓝 (independentWindow k (binLimit B))) := ht.congr hg
  apply mapLimit_of_agree htG (finiteWindowBad h hNat hδ hδ₁)
  apply Eventually.of_forall
  intro j n hn
  funext i
  have hi : ¬ BadSite δ (N j) ((n : ℤ) + h i) :=
    fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩)
  have hw := of_not_not (not_or.mp hi).1
  have hrep := (not_or.mp hi).2
  let m := ((n : ℤ) + h i).toNat
  have hm : 0 < m := by
    change 1 ≤ (n : ℤ) + h i ∧ _ at hw
    dsimp [m]
    omega
  have hmN : m ≤ (N j : ℕ) := by
    change _ ∧ (n : ℤ) + h i ≤ ((N j : ℕ) : ℤ) at hw
    dsimp [m]
    omega
  dsimp only [F, G, extendObservation]
  rw [ite_eq_left hw]
  change stickBinCounts B (factorLengths b (N j) m) =
    ShiftLimits.MarksSpec.countVector (primeBins δ B (N j)) m
  refine Eq.trans ?_ (countVector_primeBins hB hm hmN).symm
  cases b
  · exact distinct_counts hδ hB (N j) m
  · exact stickBinCounts_prime hδ hB hm hmN hrep

theorem jointLargeFactorCounts : jointLargeFactorCountsStatement := by
  classical
  intro k h hh b δ r B hδ hδ₁ hB x
  let ν := independentWindow k (binLimit B)
  have hf : frontier ({x} : Set (Fin k → Fin r → ℕ)) = ∅ :=
    (isClopen_discrete {x}).frontier_eq
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (countWindows h hh b hδ hδ₁ hB) (E := {x}) (by rw [hf]; exact measure_empty)
  have he : (ν : Measure (Fin k → Fin r → ℕ)).real {x} = ∏ i, stickPointMass B (x i) := by
    change (Measure.infinitePi (fun _ : Fin k => (binLimit B : Measure (Fin r → ℕ)))
      {x}).toReal = _
    rw [show ({x} : Set (Fin k → Fin r → ℕ)) = (Set.univ : Set (Fin k)).pi (fun i => {x i})
      by ext y; simp [funext_iff]]
    rw [← Finset.coe_univ, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _),
      ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [binLimit, ProbabilityMeasure.map_apply' _
      (measurable_stickBinCounts hB).aemeasurable (measurableSet_singleton _)]
    rfl
  rw [← he]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

private theorem measure_tendsto_zero_of_real {α τ : Type*} [MeasurableSpace α]
    {l : Filter τ} (μ : τ → Measure α) [∀ j, IsFiniteMeasure (μ j)] (S : τ → Set α)
    (ht : Tendsto (fun j => (μ j).real (S j)) l (𝓝 0)) :
    Tendsto (fun j => μ j (S j)) l (𝓝 0) := by
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_zero]
    using ENNReal.tendsto_ofReal ht

private theorem ties_tendsto {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (h : ℤ) :
    Tendsto (fun N : Positive => (ShiftSpec.uniformPrefix N : Measure ℕ)
      {n | ∃ i, factorLengths true N ((n : ℤ) + h).toNat i = δ}) atTop (𝓝 0) := by
  let E : Set LengthSequence := {a | ∃ i, a i = δ}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ i : ℕ, {a : LengthSequence | a i = δ} by ext a; simp [E]]
    exact MeasurableSet.iUnion fun i => measurableSet_eq_fun
      (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 i).continuous.measurable measurable_const
  have ht := ties_mass_tendsto_zero (baseCounts true) hδ hδ₁
    (poissonDirichletOneAvoidsEndpoint δ)
  have ht₀ : Tendsto (fun N : Positive => (ShiftSpec.uniformPrefix N : Measure ℕ).real
      {n | ∃ i, factorLengths true N n i = δ}) atTop (𝓝 0) := by
    refine (ht.comp pred_tendsto).congr fun N => ?_
    have he : (⟨(N : ℕ) - 1 + 1, by omega⟩ : Positive) = N :=
      Subtype.ext (Nat.sub_add_cancel N.pos)
    change (baseLaw true ⟨(N : ℕ) - 1 + 1, by omega⟩ : Measure LengthSequence).real E = _
    rw [he]
    unfold baseLaw LargeFactors.siteLaw LargeFactorsSpec.siteLaw
    rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply Measurable.of_discrete hE]
    simp [E, measureReal_def, factorLengths]
  apply measure_tendsto_zero_of_real
  have hd : Tendsto (fun N : Positive => (ShiftSpec.uniformPrefix N : Measure ℕ).real
      {n | ∃ i, factorLengths true N ((n : ℤ) + h).toNat i = δ} -
      (ShiftSpec.uniformPrefix N : Measure ℕ).real
        {n | ∃ i, factorLengths true N n i = δ}) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (cutoff_error (2 * (h.natAbs : ℝ)))
    intro N
    simpa only [Real.norm_eq_abs, Int.toNat_natCast] using
      event_translate_bound N (fun m => ∃ i, factorLengths true N m.toNat i = δ) h
  simpa only [sub_add_cancel, zero_add] using hd.add ht₀

private theorem noTies_limit_eq (δ : ℝ) :
    NoiseSpec.poissonDirichletOne.map (PartitionCountsSpec.truncateLengthsClosed δ) =
      NoiseSpec.poissonDirichletOne.map (truncateLengths δ) := by
  apply ProbabilityMeasure.toMeasure_injective
  repeat rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_congr ((poissonDirichletOneAvoidsEndpoint δ).mono
    fun a ha => no_ties_agree δ a ha)

/-- Project the strict-cutoff finite-window result away from its zero-dimensional mark. -/
private theorem strictLargeFactorWindows {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    Tendsto (fun N => windowLaw (fun M m =>
      extendObservation M (fun n => truncateLengths δ (primeFactorLengthsAt M n))
        (fun m' => closedFactorLengths true δ M m'.toNat) m) N h) atTop
      (𝓝 (independentWindow k (NoiseSpec.poissonDirichletOne.map (truncateLengths δ)))) := by
  classical
  apply Filter.tendsto_of_seq_tendsto
  intro N hN
  have hNat := cutoff_tendsto.comp hN
  let proj (x : sites h → LengthSequence × MarkVector 0) (i : Fin k) :=
    (x (siteEquiv h hh i)).1
  have hp : Continuous proj := continuous_pi fun i =>
    continuous_fst.comp (continuous_apply (siteEquiv h hh i))
  let outside (j : ℕ) (m : ℤ) : LengthSequence × MarkVector 0 :=
    (closedFactorLengths true δ (N j) m.toNat, 0)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (ShiftLimits.Ranked.TruncatedLists.truncatedLists_convergence
      (zeroMarks hNat) δ hδ hδ₁ (sites h) outside)
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hp
  have hlim : (ShiftLimits.TruncatedListsSpec.limitLaw δ (sites h)
      (zeroMarks hNat).covariance).map proj =
      independentWindow k (NoiseSpec.poissonDirichletOne.map (truncateLengths δ)) :=
    map_pair_window hh _
  rw [hlim] at hm
  refine hm.congr fun j => ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ShiftLimits.TruncatedListsSpec.finiteLaw, ProbabilityMeasure.toMeasure_map,
    JointPartitionsSpec.windowLaw, windowLaw, Function.comp_apply,
    Measure.map_map hp.measurable Measurable.of_discrete]
  congr 1
  funext n i
  simp only [Function.comp_apply, proj, siteEquiv_val, ShiftLimits.ProcessSpec.finiteProjection, ShiftLimits.ProcessSpec.shiftedRow,
    ShiftLimits.MarksSpec.extendObservation]
  split <;> rfl

/-- The endpoint error for a closed cutoff is controlled site by site on the
same sample. The case at or above one has the zero-padded empty list as limit. -/
private theorem closed_true {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N => windowLaw (fun M m => closedFactorLengths true δ M m.toNat) N h) atTop
      (𝓝 (independentWindow k (NoiseSpec.poissonDirichletOne.map
        (PartitionCountsSpec.truncateLengthsClosed δ)))) := by
  rw [noTies_limit_eq]
  apply Filter.tendsto_of_seq_tendsto
  intro N hN
  let F (j n : ℕ) (i : Fin k) := closedFactorLengths true δ (N j) ((n : ℤ) + h i).toNat
  let G (j n : ℕ) (i : Fin k) :=
    extendObservation (N j) (fun m => truncateLengths δ (primeFactorLengthsAt (N j) m))
      (fun m => closedFactorLengths true δ (N j) m.toNat) ((n : ℤ) + h i)
  by_cases hδ₁ : δ < 1
  · have ht := (strictLargeFactorWindows h hh hδ hδ₁).comp hN
    apply mapLimit_of_agree (F := F) (G := G) ht
      (finiteEvents_tendsto (fun i j =>
        {n | ∃ t, factorLengths true (N j) ((n : ℤ) + h i).toNat t = δ})
        (fun i => (ties_tendsto hδ hδ₁.le (h i)).comp hN))
    apply Eventually.of_forall
    intro j n hn
    funext i
    have hno : ∀ t, factorLengths true (N j) ((n : ℤ) + h i).toNat t ≠ δ :=
      fun t ht' => hn (mem_iUnion.mpr ⟨i, t, ht'⟩)
    unfold G extendObservation
    split
    · rename_i hw
      have hle : ((n : ℤ) + h i).toNat ≤ (N j : ℕ) := by omega
      simpa only [F, LargeFactorsSpec.closedFactorLengths, LargeFactorsSpec.factorLengths,
        ite_eq_left hle, ite_true] using no_ties_agree δ _ hno
    · rfl
  · let ν : ProbabilityMeasure LengthSequence := NoiseSpec.poissonDirichletOne.map (truncateLengths δ)
    have hz (a : LengthSequence) (ha : GoodList a) : truncateLengths δ a = 0 := by
      apply lp.ext
      funext i
      rw [ShiftLimits.truncateLengths_apply, ite_eq_right
        (not_lt.mpr ((GoodList.entry_le_one ha i).trans (le_of_not_gt hδ₁)))]
      rfl
    have hν : ν = ⟨Measure.dirac 0, inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (truncateLengths δ) (NoiseSpec.poissonDirichletOne : Measure LengthSequence) = _
      rw [Measure.map_congr (ae_goodList.mono hz), Measure.map_const, measure_univ, one_smul]
      rfl
    have hconst (j : ℕ) : (ShiftSpec.uniformPrefix (N j)).map (fun _ : ℕ => (0 : Fin k → LengthSequence)) =
        independentWindow k ν := by
      rw [hν]
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ, one_smul]
      change Measure.dirac (0 : Fin k → LengthSequence) = Measure.infinitePi (fun _ => Measure.dirac 0)
      exact (Measure.infinitePi_dirac (0 : Fin k → LengthSequence)).symm
    have ht : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
        (fun _ : ℕ => (0 : Fin k → LengthSequence))) atTop (𝓝 (independentWindow k ν)) := by
      simpa only [hconst] using tendsto_const_nhds
    let tie (i : Fin k) (j : ℕ) : Set ℕ :=
      {n | ∃ t, factorLengths true (N j) ((n : ℤ) + h i).toNat t = 1}
    let bad (j : ℕ) : Set ℕ := ⋃ i, {n | BadSite (1 / 2) (N j) ((n : ℤ) + h i)}
    have hT := finiteEvents_tendsto tie (fun i => (ties_tendsto zero_lt_one le_rfl (h i)).comp hN)
    have hB := finiteWindowBad h (cutoff_tendsto.comp hN)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 1 by norm_num)
    have hS : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j) : Measure ℕ)
        (bad j ∪ ⋃ i, tie i j)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
        (by simpa only [zero_add] using hB.add hT) (fun _ => bot_le)
      exact fun _ => measure_union_le _ _
    apply mapLimit_of_agree (F := F) ht hS
    filter_upwards [hN.eventually ((cutoff_tendsto).eventually (eventually_ge_atTop 2))] with j hj
    intro n hn
    funext i
    have hi : ¬ BadSite (1 / 2) (N j) ((n : ℤ) + h i) :=
      fun hi => hn (Or.inl (mem_iUnion.mpr ⟨i, hi⟩))
    have hw : 1 ≤ (n : ℤ) + h i ∧ (n : ℤ) + h i ≤ ((N j : ℕ) : ℤ) :=
      of_not_not (not_or.mp hi).1
    let m := ((n : ℤ) + h i).toNat
    have hm : 0 < m := by dsimp [m]; omega
    have hmN : m ≤ (N j : ℕ) := by dsimp [m]; omega
    have ha := goodList_primeFactorLengthsAt (show 1 < (N j : ℕ) from hj) hm hmN
    have hno (t : ℕ) : primeFactorLengthsAt (N j) m t ≠ 1 :=
      fun ht' => hn (Or.inr (mem_iUnion.mpr ⟨i, t, ht'⟩))
    change closedFactorLengths true δ (N j) m = 0
    simp only [LargeFactorsSpec.closedFactorLengths, LargeFactorsSpec.factorLengths,
      ite_eq_left hmN, ite_true]
    apply lp.ext
    funext t
    rw [truncateLengthsClosed_apply, ite_eq_right]
    · rfl
    · exact not_le.mpr ((lt_of_le_of_ne (GoodList.entry_le_one ha t) (hno t)).trans_le
        (le_of_not_gt hδ₁))

theorem jointClosedLargeFactors : jointClosedLargeFactorsStatement := by
  intro k h hh b δ hδ
  cases b
  · apply Filter.tendsto_of_seq_tendsto
    intro N hN
    let F (j n : ℕ) (i : Fin k) := closedFactorLengths false δ (N j) ((n : ℤ) + h i).toNat
    let G (j n : ℕ) (i : Fin k) := closedFactorLengths true δ (N j) ((n : ℤ) + h i).toNat
    let S (i : Fin k) (j : ℕ) := {n : ℕ | G j n i ≠ F j n i}
    have ht := (closed_true h hh hδ).comp hN
    apply mapLimit_of_agree (F := F) (G := G) ht (finiteEvents_tendsto S ?_)
    · apply Eventually.of_forall
      intro j n hn
      funext i
      exact (of_not_not fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩)).symm
    · intro i
      apply measure_tendsto_zero_of_real
      exact (LargeFactors.closedFactorLengthsAgree (h i) δ hδ).comp hN
  · exact closed_true h hh hδ

end
end ComplexShiftLimits.JointPartitions
