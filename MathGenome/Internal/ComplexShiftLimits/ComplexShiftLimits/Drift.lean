import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Drift
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Real.Sqrt

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology BigOperators

namespace ComplexShiftLimits

noncomputable section

/-- The cutoff-dependent normalized magnitude path. -/
abbrev normalizedModulus := DriftSpec.normalizedModulus

private theorem tendsto_map_parameter
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {a : ℕ → ℝ} {c : ℝ}
    (hP : Tendsto P atTop (𝓝 μ)) (ha : Tendsto a atTop (𝓝 c))
    {F : ℝ × X → Y} (hF : Continuous F) :
    Tendsto (fun j => (P j).map (fun x => F (a j, x))) atTop
      (𝓝 (μ.map (fun x => F (c, x)))) := by
  have heq (r : ℝ) (ν : ProbabilityMeasure X) :
      ((diracProba r).prod ν).map F = ν.map (fun x => F (r, x)) := by
    apply Subtype.ext
    have hm : Measurable (Prod.mk r : X → ℝ × X) := measurable_prodMk_left
    simp only [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map]
    change Measure.map F ((Measure.dirac r).prod (ν : Measure X)) =
      Measure.map (fun x => F (r, x)) (ν : Measure X)
    rw [Measure.dirac_prod, Measure.map_map hF.measurable hm]
    rfl
  have hp := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp ha).prodMk_nhds hP)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hF
  simpa only [Function.comp_apply, heq] using ht

private def modulusPath (x : ShiftSpec.Path ℂ) : ShiftSpec.Path ℝ := fun h => ‖x h‖

private theorem continuous_modulusPath : Continuous modulusPath := by
  exact continuous_pi fun h => (continuous_apply h).norm

private theorem continuous_normalizedModulus :
    Continuous (fun p : ℝ × ShiftSpec.Path ℂ => normalizedModulus p.1 p.2) := by
  apply continuous_pi
  intro h
  change Continuous (fun p : ℝ × ShiftSpec.Path ℂ => Real.exp (-p.1) * ‖p.2 h‖)
  fun_prop

private theorem map_normalized_cancel (μ : ShiftSpec.ProcessLaw ℂ) (c : ℝ) :
    (μ.map (normalizedModulus c)).map (fun x : ShiftSpec.Path ℝ => fun h =>
      Real.exp c * x h) = μ.map modulusPath := by
  have h₁ : Continuous (normalizedModulus c) :=
    continuous_normalizedModulus.comp (continuous_const.prodMk continuous_id)
  have h₂ : Continuous (fun x : ShiftSpec.Path ℝ => fun h => Real.exp c * x h) :=
    continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  apply Subtype.ext
  simp only [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map h₂.measurable h₁.measurable]
  congr 1
  ext x h
  change Real.exp c * (Real.exp (-c) * ‖x h‖) = ‖x h‖
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem zeroCentreLimit : DriftSpec.zeroCentreLimit := by
  intro laws centre radius hrad hc
  have hnorm : Tendsto (fun j => (laws j).map modulusPath) atTop
      (𝓝 (diracProba (0 : ShiftSpec.Path ℝ))) := by
    have ht := tendsto_map_parameter hrad (Real.tendsto_exp_atBot.comp hc)
      (F := fun p : ℝ × ShiftSpec.Path ℝ => fun h => p.1 * p.2 h)
      (continuous_pi fun _ => continuous_fst.mul ((continuous_apply _).comp continuous_snd))
    have hz : (radius.map fun x : ShiftSpec.Path ℝ => fun h => (0 : ℝ) * x h) =
        diracProba (0 : ShiftSpec.Path ℝ) := by
      have hzero : (fun (x : ShiftSpec.Path ℝ) (h : ℤ) => (0 : ℝ) * x h) =
          fun _ => (0 : ShiftSpec.Path ℝ) := by ext x h; simp
      rw [hzero]
      apply Subtype.ext
      change Measure.map (fun _ : ShiftSpec.Path ℝ => (0 : ShiftSpec.Path ℝ))
        (radius : Measure (ShiftSpec.Path ℝ)) = Measure.dirac 0
      simp [Measure.map_const]
    simpa only [Function.comp_apply, map_normalized_cancel, hz] using ht
  change Tendsto laws atTop (𝓝 (diracProba (0 : ShiftSpec.Path ℂ)))
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  by_cases h0 : (0 : ShiftSpec.Path ℂ) ∈ U
  · have hfilter : Tendsto (id : ShiftSpec.Path ℂ → ShiftSpec.Path ℂ)
        (comap modulusPath (𝓝 0)) (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun h => tendsto_zero_iff_norm_tendsto_zero.2 ?_
      exact (tendsto_pi_nhds.1 (tendsto_comap : Tendsto modulusPath
        (comap modulusPath (𝓝 0)) (𝓝 0))) h
    obtain ⟨W, hW, hWU⟩ := mem_comap.1 (hfilter (hU.mem_nhds h0))
    obtain ⟨V, hVW, hV, h0V⟩ := mem_nhds_iff.1 hW
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hnorm hV
    rw [diracProba_toMeasure_apply_of_mem h0V] at hle
    rw [diracProba_toMeasure_apply_of_mem h0]
    refine hle.trans (Filter.liminf_le_liminf ?_)
    exact Eventually.of_forall fun j => by
      rw [ProbabilityMeasure.map_apply' _ continuous_modulusPath.measurable.aemeasurable
        hV.measurableSet]
      exact measure_mono ((preimage_mono hVW).trans hWU)
  · simp [diracProba, Measure.dirac_apply, h0]

private theorem positive_threshold (radius : ShiftSpec.ProcessLaw ℝ)
    (hpos : (radius : Measure (ShiftSpec.Path ℝ)) {x | 0 < x 0} ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ 0 < (radius : Measure (ShiftSpec.Path ℝ)) {x | d < x 0} := by
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have heq : {x : ShiftSpec.Path ℝ | 0 < x 0} = ⋃ n, {x | t n < x 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hx => (ht.eventually (gt_mem_nhds hx)).exists,
      fun ⟨n, hn⟩ => (htpos n).trans hn⟩
  by_contra! hn
  apply hpos
  rw [heq, measure_iUnion_null_iff]
  exact fun n => nonpos_iff_eq_zero.mp (hn _ (htpos n))

theorem infiniteCentreNotTight : DriftSpec.infiniteCentreNotTight := by
  intro laws centre radius hrad hpos hc htight
  obtain ⟨d, hd, hmass⟩ := positive_threshold radius hpos
  let V : Set (ShiftSpec.Path ℝ) := {x | d < x 0}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_apply 0)
  obtain ⟨ε, hε, hεlt⟩ := exists_between hmass
  obtain ⟨K, hK, hKm⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight ε hε
  obtain ⟨R, hR⟩ := (hK.image ((continuous_apply (0 : ℤ)).norm)).bddAbove
  have hlarge : ∀ᶠ j in atTop, R ≤ Real.exp (centre j) * d := by
    exact (Real.tendsto_exp_atTop.comp hc).atTop_mul_const hd |>.eventually_ge_atTop R
  have hbound : ∀ᶠ j in atTop,
      (((laws j).map (normalizedModulus (centre j))) : Measure (ShiftSpec.Path ℝ)) V ≤ ε := by
    filter_upwards [hlarge] with j hj
    have hcont : Continuous (normalizedModulus (centre j)) :=
      continuous_normalizedModulus.comp (continuous_const.prodMk continuous_id)
    rw [ProbabilityMeasure.map_apply' _ hcont.measurable.aemeasurable hV.measurableSet]
    refine (measure_mono ?_).trans (hKm _ (mem_range_self j))
    intro x hx hxK
    have hxd : d < Real.exp (-(centre j)) * ‖x 0‖ := hx
    have hm := mul_lt_mul_of_pos_left hxd (Real.exp_pos (centre j))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
    exact (not_lt_of_ge (hR ⟨x, hxK, rfl⟩)) (hj.trans_lt hm)
  exact hεlt.not_ge ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hrad hV).trans
    (liminf_le_of_le (by isBoundedDefault) fun _ hb =>
      ((hb.and hbound).exists.elim fun _ hx => hx.1.trans hx.2)))

private def scaleRadius (c : ℝ) (x : ShiftSpec.Path ℝ) : ShiftSpec.Path ℝ :=
  fun h => Real.exp c * x h

private theorem continuous_scaleRadius (c : ℝ) : Continuous (scaleRadius c) :=
  continuous_pi fun _ => continuous_const.mul (continuous_apply _)

theorem rescaledRadiusIdentifiable : DriftSpec.rescaledRadiusIdentifiable := by
  intro radius hpos
  change Function.Injective (fun c => radius.map (scaleRadius c))
  -- A bounded decreasing test of the radius is strictly decreasing in the scale
  -- on the positive-mass set where the origin is live.
  let test (x : ShiftSpec.Path ℝ) := Real.exp (-|x 0|)
  have htest : Continuous test := Real.continuous_exp.comp
    ((continuous_apply 0).abs.neg)
  let F (c : ℝ) := test ∘ scaleRadius c
  have hF (c : ℝ) : Integrable (F c) (radius : Measure (ShiftSpec.Path ℝ)) := by
    refine Integrable.of_bound (htest.comp (continuous_scaleRadius c)).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    change ‖Real.exp (-|scaleRadius c x 0|)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hstrict : StrictAnti (fun c => ∫ x, F c x ∂(radius : Measure (ShiftSpec.Path ℝ))) := by
    intro a b hab
    have hle (x : ShiftSpec.Path ℝ) : F b x ≤ F a x := by
      change Real.exp (-|Real.exp b * x 0|) ≤ Real.exp (-|Real.exp a * x 0|)
      simp only [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab.le) (abs_nonneg _)
    have hlt (x : ShiftSpec.Path ℝ) (hx : 0 < x 0) : F b x < F a x := by
      change Real.exp (-|Real.exp b * x 0|) < Real.exp (-|Real.exp a * x 0|)
      simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hx, Real.exp_lt_exp,
        neg_lt_neg_iff]
      exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hab) hx
    have hdiff : 0 < ∫ x, (F a x - F b x) ∂(radius : Measure (ShiftSpec.Path ℝ)) := by
      apply (integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (hle x))
        ((hF a).sub (hF b))).2
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos)
        (measure_mono fun x hx => (sub_pos.mpr (hlt x hx)).ne')
    rw [integral_sub (hF a) (hF b)] at hdiff
    exact sub_pos.mp hdiff
  intro a b hab
  apply hstrict.injective
  have hintegral (c : ℝ) :
      (∫ x, test x ∂(radius.map (scaleRadius c) : Measure (ShiftSpec.Path ℝ))) =
      ∫ x, F c x ∂(radius : Measure (ShiftSpec.Path ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (continuous_scaleRadius c).measurable.aemeasurable
      htest.measurable.aestronglyMeasurable
  change (∫ x, F a x ∂(radius : Measure (ShiftSpec.Path ℝ))) =
    ∫ x, F b x ∂(radius : Measure (ShiftSpec.Path ℝ))
  change radius.map (scaleRadius a) = radius.map (scaleRadius b) at hab
  rw [← hintegral a, ← hintegral b, hab]

private theorem tight_of_tendsto
    {laws : ℕ → ShiftSpec.ProcessLaw ℂ} {observed : ShiftSpec.ProcessLaw ℂ}
    (h : Tendsto laws atTop (𝓝 observed)) :
    IsTightMeasureSet (range fun j => (laws j : Measure (ShiftSpec.Path ℂ))) := by
  let := upgradeIsCompletelyMetrizable (ShiftSpec.Path ℂ)
  have hcompact : IsCompact (closure (range laws)) :=
    (h.isCompact_insert_range.closure_of_subset (subset_insert _ _))
  convert isTightMeasureSet_of_isCompact_closure hcompact using 1
  ext μ
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨laws j, mem_range_self j, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact mem_range_self j

theorem finiteCentreLimit : DriftSpec.finiteCentreLimit := by
  intro laws centre radius observed hrad hpos hobs hnz
  let f (j : ℕ) : EReal := (centre j : EReal)
  have hcluster (z : EReal) (hz : MapClusterPt z atTop f) :
      ∃ c : ℝ, z = (c : EReal) ∧ radius.map (scaleRadius c) = observed.map modulusPath := by
    obtain ⟨ψ, hψ, hzψ⟩ := hz.tendsto_subseq
    have hψ' := hψ.tendsto_atTop
    have hr := hrad.comp hψ'
    have ho := hobs.comp hψ'
    induction z using EReal.rec with
    | bot =>
      have hb := EReal.tendsto_coe_nhds_bot_iff.1 hzψ
      exact (hnz (tendsto_nhds_unique ho
        (zeroCentreLimit (laws ∘ ψ) (centre ∘ ψ) radius hr hb))).elim
    | top =>
      have ht := EReal.tendsto_coe_nhds_top_iff.1 hzψ
      exact (infiniteCentreNotTight (laws ∘ ψ) (centre ∘ ψ) radius hr hpos ht
        (tight_of_tendsto ho)).elim
    | coe c =>
      refine ⟨c, rfl, ?_⟩
      have hc := EReal.tendsto_coe.1 hzψ
      have ht := tendsto_map_parameter hr (Real.continuous_exp.continuousAt.tendsto.comp hc)
        (F := fun p : ℝ × ShiftSpec.Path ℝ => fun h => p.1 * p.2 h)
        (continuous_pi fun _ => continuous_fst.mul ((continuous_apply _).comp continuous_snd))
      have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ho
        continuous_modulusPath
      simp only [Function.comp_apply, map_normalized_cancel] at ht
      exact tendsto_nhds_unique ht hm
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := f) (by simp)
  obtain ⟨c, -, hc⟩ := hcluster z hz
  have hf : Tendsto f atTop (𝓝 (c : EReal)) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro w hw
    obtain ⟨d, rfl, hd⟩ := hcluster w hw
    have heq : d = c := rescaledRadiusIdentifiable radius hpos (hd.trans hc.symm)
    rw [heq]
  exact ⟨c, EReal.tendsto_coe.1 hf, fun d hd => tendsto_nhds_unique hd (EReal.tendsto_coe.1 hf)⟩

open RadialSpec (RadialLogWeights AdmissibleRadial smallRadialWeight radialCentre)
open ResidueSpec (primesThrough valuationMean)

private theorem mem_primesThrough {N : ℕ} {p : Nat.Primes} :
    p ∈ primesThrough N ↔ p.val ≤ N := by
  unfold primesThrough
  exact (Finset.mem_subtype (p := Nat.Prime) (s := Finset.range (N + 1))
    (a := p)).trans (Finset.mem_range.trans Nat.lt_succ_iff)

private theorem summable_smallRadialSquares (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ha : AdmissibleRadial B a) :
    Summable (fun p : Nat.Primes => (smallRadialWeight B a p) ^ 2 / (p.val : ℝ)) := by
  classical
  let g (p : Nat.Primes) := if hp : p ∉ B then min 1 ((a ⟨p, hp⟩) ^ 2) / (p.val : ℝ) else 0
  have hg : Summable g := by
    have hs : Summable (fun p : {p : Nat.Primes // p ∉ B} => g p.val) := by
      refine ha.2.congr fun p => ?_
      have hp : p.val ∉ B := p.property
      simp only [g, dite_eq_left hp]
    refine ((summable_subtype_iff_indicator (s := Bᶜ) (f := g)).1 hs).congr fun p => ?_
    by_cases hp : p ∈ B <;> simp [g, hp, indicator, Set.mem_compl_iff]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) hg
  by_cases hp : p ∈ B
  · simp [smallRadialWeight, g, hp]
  by_cases h : |a ⟨p, hp⟩| ≤ 1
  · have hs : (a ⟨p, hp⟩) ^ 2 ≤ 1 := by
      rw [← sq_abs (a ⟨p, hp⟩)]
      nlinarith [abs_nonneg (a ⟨p, hp⟩)]
    simp [smallRadialWeight, g, hp, h, hs]
  · simp [smallRadialWeight, g, hp, h]
    positivity

theorem radialCentreWindow : DriftSpec.radialCentreWindow := by
  classical
  intro B a ha A hA ε hε
  let w := smallRadialWeight B a
  let u (p : Nat.Primes) := (w p) ^ 2 / (p.val : ℝ)
  let v (p : Nat.Primes) := 1 / (p.val : ℝ)
  have hu : Summable u := summable_smallRadialSquares B a ha
  have hu₀ (p : Nat.Primes) : 0 ≤ u p := by dsimp [u]; positivity
  have hv₀ (p : Nat.Primes) : 0 ≤ v p := by dsimp [v]; positivity
  let C := Real.sqrt (A + 1)
  let δ := ε / (2 * C)
  have hC : 0 < C := Real.sqrt_pos.2 (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hs⟩ := cauchySeq_finset_iff_sum_vanishing.1 hu.hasSum.cauchySeq
    (Iio (δ ^ 2)) (gt_mem_nhds (sq_pos_of_pos hδ))
  let L := s.sup Subtype.val
  filter_upwards [eventually_ge_atTop (max 1 L)] with N hN
  intro M hNM hM
  let T := primesThrough M \ primesThrough N
  have hsub : primesThrough N ⊆ primesThrough M := fun p hp =>
    mem_primesThrough.2 ((mem_primesThrough.1 hp).trans hNM)
  have hTp (p) (hp : p ∈ T) : N < p.val ∧ p.val ≤ M := by
    have hh := Finset.mem_sdiff.1 hp
    exact ⟨lt_of_not_ge fun h => hh.2 (mem_primesThrough.2 h), mem_primesThrough.1 hh.1⟩
  have hdisj : Disjoint T s := by
    refine Finset.disjoint_left.2 fun p hp hps => ?_
    exact (hTp p hp).1.not_ge ((Finset.le_sup (f := Subtype.val) hps).trans
      ((le_max_right 1 L).trans hN))
  have hsmall : ∑ p ∈ T, u p < δ ^ 2 := hs T hdisj
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 L).trans hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hcard : (T.card : ℝ) ≤ M + 1 := by
    have hh : T.card ≤ (Finset.range (M + 1)).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le (hTp p hp).2))
        Subtype.val_injective.injOn
    simp only [Finset.card_range] at hh
    exact_mod_cast hh
  -- In a fixed multiplicative window, the reciprocal sum is bounded by
  -- the number of integers in the window divided by the lower cutoff.
  have hrecip : ∑ p ∈ T, v p ≤ A + 1 := calc
    ∑ p ∈ T, v p ≤ ∑ _p ∈ T, (1 : ℝ) / N := by
      refine Finset.sum_le_sum fun p hp => one_div_le_one_div_of_le hN₀ ?_
      exact_mod_cast (hTp p hp).1.le
    _ = (T.card : ℝ) / N := by simp [div_eq_mul_inv]
    _ ≤ A + 1 := by
      apply (div_le_iff₀ hN₀).2
      calc
        (T.card : ℝ) ≤ M + 1 := hcard
        _ ≤ A * N + N := add_le_add hM hN1
        _ = (A + 1) * N := by ring
  have hweight (p : Nat.Primes) :
      |w p * valuationMean p| ≤ 2 * (Real.sqrt (u p) * Real.sqrt (v p)) := by
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hp₀ : (0 : ℝ) < p.val := by linarith
    have hsqrt : Real.sqrt (u p) * Real.sqrt (v p) = |w p| / (p.val : ℝ) := by
      rw [← Real.sqrt_mul (hu₀ p)]
      have heq : u p * v p = (w p / (p.val : ℝ)) ^ 2 := by
        dsimp [u, v]
        ring
      rw [heq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hp₀]
    have hden : (0 : ℝ) < (p.val : ℝ) - 1 := by linarith
    rw [hsqrt, abs_mul, valuationMean, abs_of_pos (one_div_pos.2 hden), mul_one_div]
    have hh : (1 : ℝ) / ((p.val : ℝ) - 1) ≤ 2 / (p.val : ℝ) :=
      (div_le_div_iff₀ hden hp₀).2 (by linarith)
    calc
      |w p| / ((p.val : ℝ) - 1) = |w p| * (1 / ((p.val : ℝ) - 1)) := by ring
      _ ≤ |w p| * (2 / (p.val : ℝ)) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = 2 * (|w p| / (p.val : ℝ)) := by ring
  have hdiff : radialCentre B a M - radialCentre B a N =
      ∑ p ∈ T, w p * valuationMean p := by
    rw [radialCentre, radialCentre, ← Finset.sum_sdiff hsub]
    ring
  have hsqrt : Real.sqrt (∑ p ∈ T, u p) < δ := by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun p _ => hu₀ p) hsmall
  calc
    |radialCentre B a M - radialCentre B a N| ≤ ∑ p ∈ T, |w p * valuationMean p| := by
      rw [hdiff]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2 * (∑ p ∈ T, Real.sqrt (u p) * Real.sqrt (v p)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hweight p
    _ ≤ 2 * (Real.sqrt (∑ p ∈ T, u p) * Real.sqrt (∑ p ∈ T, v p)) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le T hu₀ hv₀) (by norm_num)
    _ ≤ 2 * (Real.sqrt (∑ p ∈ T, u p) * C) := by
      gcongr
      exact Real.sqrt_le_sqrt hrecip
    _ < 2 * (δ * C) := by gcongr
    _ = ε := by dsimp [δ]; field_simp

end
end ComplexShiftLimits
