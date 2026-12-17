import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Orthogonality
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopologicalObserver
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Chowla
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Disjoint
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FinitePhase
import Batteries.Tactic.OpenPrivate

open Filter Function Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology BoundedContinuousFunction
open ShiftLimits.ProcessSpec (Stationary shiftedRow firstProcessMarginal secondProcessMarginal
  pairPaths iid)
open ComplexShiftLimits.ShiftSpec
open ComplexShiftLimits.ResidueSpec (ProfiniteInt residueHaar translate)
open ComplexShiftLimits.ZeroBackgroundSpec (profiniteResiduePath profiniteResidueLaw)

namespace ComplexShiftLimits.Orthogonality

noncomputable section

open OrthogonalitySpec
open private integral_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
private theorem probability_map_comp {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : ProbabilityMeasure A)
    {f : A → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem average_integral {Y : Type*} (T : Y → Y) (φ : Y → ℂ) (y : Y)
    (u : Positive → ℂ) (N : Positive) :
    weightedAverage T φ y u N =
      ∫ n, extend u (n : ℤ) * φ (T^[n] y) ∂(uniformPrefix N : Measure ℕ) := by
  rw [integral_uniformPrefix]
  simp [weightedAverage, ShiftSpec.extend, div_eq_mul_inv, mul_comm, Complex.real_smul]

private theorem continuous_sites {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) : Continuous (fun x : Path A => fun h => f (x h)) :=
  continuous_pi fun h => hf.comp (continuous_apply h)

private theorem map_empirical {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (a : Path A) (f : A → B) (hf : Measurable f) (N : Positive) :
    (empiricalLaw a N).map (fun x h => f (x h)) = empiricalLaw (f ∘ a) N := by
  simp only [ShiftLimits.ProcessSpec.empiricalLaw]
  exact probability_map_comp _ (f := shiftedRow a) (g := fun x : Path A => fun h => f (x h))
    (measurable_of_countable _) (Measurable.of_eval fun h => hf.comp (measurable_pi_apply h))

private def observer {Y : Type*} (T : Y → Y) (φ : Y → ℂ) (y : Y) : Path ℂ :=
  extend (fun n : Positive => φ (T^[(n : ℕ)] y))

private abbrev Disk (R : ℝ) := Metric.closedBall (0 : ℂ) R

private instance diskCompact (R : ℝ) : CompactSpace (Disk R) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private theorem observer_bounded {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (φ : Y → ℂ) (hφ : Continuous φ) (y : Y) :
    ∃ R : ℝ, ∀ h, observer T φ y h ∈ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := (isCompact_univ.image hφ).isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max R 1, ?_⟩
  intro h
  by_cases hh : 0 < h
  · exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hR (by
      simp only [observer, ShiftSpec.extend, dite_eq_left hh]
      exact mem_image_of_mem _ (mem_univ _)))
  · simp [observer, ShiftSpec.extend, hh, Metric.mem_closedBall, dist_eq_norm]

private def readTest {A : Type*} [TopologicalSpace A] [CompactSpace A] {R : ℝ}
    (f : A → ℂ) (hf : Continuous f) : Path (A × Disk R) →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact ⟨_, (hf.comp (continuous_fst.comp (continuous_apply 0))).mul
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply 0)))⟩

/-- Compactness reduces the ordinary correlation to a continuous test on each joint limit. -/
private theorem average_zero_of_limits {Y A : Type*} [MetricSpace Y] [CompactSpace Y]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    (T : Y → Y) (φ : Y → ℂ) (hφ : Continuous φ) (y : Y) (f : Positive → ℂ)
    (a : Path A) (read : A → ℂ) (hr : Continuous read)
    (ha : read ∘ a = extend f)
    (hz : ∀ {R : ℝ} (N : ℕ → Positive) (b : Path (Disk R)) (μ : ProcessLaw (A × Disk R)),
      ((↑) : Disk R → ℂ) ∘ b = observer T φ y →
      IsShiftLimitAlong (fun _ => pairPaths a b) N μ →
      (∫ x, read (x 0).1 * ((x 0).2 : ℂ) ∂μ.toMeasure) = 0) :
    Tendsto (weightedAverage T φ y f) atTop (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro N hN
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hbad⟩ := hn
  obtain ⟨k, hk, hkbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨R, hR⟩ := observer_bounded T φ hφ y
  let b : Path (Disk R) := fun h => ⟨observer T φ y h, hR h⟩
  let ν j := empiricalLaw (pairPaths a b) (N (k j))
  obtain ⟨μ, l, hl, hμ⟩ := ComplexShiftLimits.probabilityMeasureSubsequence ν
  have hn' : Tendsto (fun j => ((N (k (l j))) : ℕ)) atTop atTop :=
    tendsto_PNat_val_atTop_atTop.comp (hN.comp (hk.tendsto_atTop.comp hl.tendsto_atTop))
  have hz' := hz (N ∘ k ∘ l) b μ rfl ⟨hn', hμ⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ (readTest read hr)
  change Tendsto (fun j => ∫ x, read (x 0).1 * ((x 0).2 : ℂ) ∂(ν (l j)).toMeasure)
    atTop (𝓝 (∫ x, read (x 0).1 * ((x 0).2 : ℂ) ∂μ.toMeasure)) at h
  rw [hz'] at h
  have hh : Tendsto (fun j => weightedAverage T φ y f (N (k (l j)))) atTop (𝓝 0) := by
    refine h.congr fun j => ?_
    rw [average_integral]
    simp only [ν, ShiftLimits.ProcessSpec.empiricalLaw]
    rw [ProbabilityMeasure.toMeasure_map]
    have ht : Measurable (fun x : Path (A × Disk R) => read (x 0).1 * ((x 0).2 : ℂ)) :=
      (readTest (R := R) read hr).continuous.measurable
    rw [integral_map (measurable_of_countable _).aemeasurable ht.aestronglyMeasurable]
    apply integral_congr_ae
    have hpos : ∀ᵐ n ∂(uniformPrefix (N (k (l j))) : Measure ℕ), 0 < n := by
      change ∀ᵐ n ∂(uniformOn (Icc 1 (N (k (l j))).val)), 0 < n
      unfold uniformOn ProbabilityTheory.cond
      exact Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Icc).mono fun n hn => hn.1) _
    filter_upwards [hpos] with n hn0
    change read (a ((n : ℤ) + 0)) * observer T φ y ((n : ℤ) + 0) = _
    simp only [add_zero, ← Function.comp_apply (f := read) (g := a), ha]
    simp [observer, ShiftSpec.extend, hn0]
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hh ε hε).exists
  exact (not_lt_of_ge (hkbad (l j))) hj

open private stationary_image stationary_iid_independent from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftWithResidues

private theorem observer_entropy {Y A : Type*} [MetricSpace Y] [CompactSpace Y]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    (T : Y → Y) (hT : Continuous T) (hzero : Dynamics.coverEntropy T univ = 0)
    (φ : Y → ℂ) (hφ : Continuous φ) (y : Y) {R : ℝ}
    (N : ℕ → Positive) (a : Path A) (b : Path (Disk R)) (μ : ProcessLaw (A × Disk R))
    (hb : ((↑) : Disk R → ℂ) ∘ b = observer T φ y)
    (hμ : IsShiftLimitAlong (fun _ => pairPaths a b) N μ) :
    EntropySpec.processEntropy (μ.map (fun x h => ((x h).2 : ℂ))) = 0 := by
  let g : A × Disk R → ℂ := fun p => p.2
  have hg : Continuous g := continuous_subtype_val.comp continuous_snd
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 (continuous_sites hg)
  have he : g ∘ pairPaths a b = observer T φ y := hb
  apply TopologicalObserver.ordinaryObserverZero T hT hzero φ hφ y N
  refine ⟨hμ.1, ?_⟩
  change Tendsto (fun j => empiricalLaw (observer T φ y) (N j)) atTop
    (𝓝 (μ.map (fun x h => g (x h))))
  simpa only [map_empirical _ _ hg.measurable, he] using hm

/-- The independent centered tag cancels even after weighting by both zero-entropy factors. -/
private theorem centered_joint_integral {A : Type*} [MeasurableSpace A] {R : ℝ}
    (μ : ProcessLaw (A × Disk R)) (hμ : Stationary μ)
    (z : A → ProfiniteInt) (hz : Measurable z)
    (tag : A → Circle) (ht : Measurable tag) (ν : ProbabilityMeasure Circle)
    (htag : μ.map (fun x h => tag (x h).1) = iid ν)
    (hres : μ.map (fun x h => z (x h).1) = profiniteResidueLaw)
    (hobs : EntropySpec.processEntropy (μ.map (fun x h => ((x h).2 : ℂ))) = 0)
    (hmean : (∫ c : Circle, (c : ℂ) ∂(ν : Measure Circle)) = 0)
    (f : A → ℂ) (w : ProfiniteInt → ℂ) (hw : Measurable w)
    (hf : ∀ᵐ x ∂μ.toMeasure, f (x 0).1 = (tag (x 0).1 : ℂ) * w (z (x 0).1)) :
    (∫ x, f (x 0).1 * ((x 0).2 : ℂ) ∂μ.toMeasure) = 0 := by
  let B : Path (A × Disk R) → Path (ProfiniteInt × ℂ) :=
    fun x h => (z (x h).1, (x h).2)
  let C : Path (A × Disk R) → Path Circle := fun x h => tag (x h).1
  have hB : Measurable B := Measurable.of_eval fun h =>
    ((hz.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)).comp
      (measurable_pi_apply h)
  have hC : Measurable C := Measurable.of_eval fun h =>
    (ht.comp measurable_fst).comp (measurable_pi_apply h)
  have hstat : Stationary (μ.map B) := stationary_image hμ hB (fun _ => rfl)
  have hfirst : firstProcessMarginal (μ.map B) = profiniteResidueLaw :=
    (probability_map_comp μ hB (Measurable.of_eval fun i =>
      measurable_fst.comp (measurable_pi_apply i))).trans hres
  have hsecond : EntropySpec.processEntropy (secondProcessMarginal (μ.map B)) = 0 := by
    change EntropySpec.processEntropy ((μ.map B).map (fun x h => (x h).2)) = 0
    let f : Path (ProfiniteInt × ℂ) → Path ℂ := fun x h => (x h).2
    have hf : Measurable f := Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)
    change EntropySpec.processEntropy ((μ.map B).map f) = 0
    rw [probability_map_comp μ hB hf]
    exact hobs
  have hBzero := ComplexShiftLimits.processEntropyPairZero _ hstat
    (by rw [hfirst]; exact ComplexShiftLimits.profiniteResidueEntropyZero) hsecond
  have hprod := stationary_iid_independent hμ hC hB (fun _ => rfl) (fun _ => rfl) ν htag hBzero
  let cw (c : Path Circle) : ℂ := c 0
  let bw (b : Path (ProfiniteInt × ℂ)) : ℂ := w (b 0).1 * (b 0).2
  have hcw : Measurable cw := measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hbw : Measurable bw :=
    ((hw.comp measurable_fst).mul measurable_snd).comp
      (measurable_pi_apply (X := fun _ : ℤ => ProfiniteInt × ℂ) 0)
  let g (p : Path Circle × Path (ProfiniteInt × ℂ)) : ℂ := cw p.1 * bw p.2
  have hg : Measurable g := (hcw.comp measurable_fst).mul (hbw.comp measurable_snd)
  have hmean' : (∫ c, cw c ∂(iid ν : Measure (Path Circle))) = 0 := by
    have hm := ShiftLimits.marginal_iid ν (0 : ℤ)
    rw [← hm] at hmean
    change (∫ z : Circle, (z : ℂ) ∂((iid ν).map (fun c : Path Circle => c 0)).toMeasure) = 0 at hmean
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_pi_apply (0 : ℤ)).aemeasurable
        (measurable_subtype_coe : Measurable ((↑) : Circle → ℂ)).aestronglyMeasurable] at hmean
    exact hmean
  calc
    _ = ∫ x, g (C x, B x) ∂μ.toMeasure := integral_congr_ae (hf.mono fun x hx => by
      simp only [g, cw, bw, C, B, hx, mul_assoc])
    _ = ∫ p, g p ∂((iid ν : Measure (Path Circle)).prod (μ.map B).toMeasure) := by
      rw [← hprod, integral_map (hC.prodMk hB).aemeasurable hg.aestronglyMeasurable]
    _ = 0 := by
      rw [show (∫ p, g p ∂((iid ν : Measure (Path Circle)).prod (μ.map B).toMeasure)) =
          (∫ c, cw c ∂(iid ν : Measure (Path Circle))) *
            (∫ b, bw b ∂(μ.map B).toMeasure) from integral_prod_mul cw bw, hmean', zero_mul]


open ChowlaSpec
open ShiftLimits.SignHarmonicsSpec (fairSign)
open private liouville_norm moebius_norm measurable_mask measurable_limitObservation
  iid_odd_moment continuous_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Chowla

private def complexPhase (z : ℂ) : Circle := Circle.exp (Complex.arg z)

private theorem measurable_complexPhase : Measurable complexPhase :=
  Circle.exp.continuous.measurable.comp Complex.measurable_arg

private theorem complexPhase_coe (z : Circle) : complexPhase (z : ℂ) = z :=
  Circle.exp_arg z

private theorem fairSign_centered :
    (∫ c : Circle, (c : ℂ) ∂(fairSign : Measure Circle)) = 0 := by
  have h := iid_odd_moment {0} (fun _ => 1) (by
    refine ⟨0, Finset.mem_singleton_self _, ?_⟩
    decide)
  simp only [Finset.prod_singleton, pow_one] at h
  have hm := ShiftLimits.marginal_iid fairSign (0 : ℤ)
  rw [← hm]
  change (∫ c : Circle, (c : ℂ) ∂((iid fairSign).map (fun x : Path Circle => x 0)).toMeasure) = 0
  rw [ProbabilityMeasure.toMeasure_map]
  exact (integral_map (measurable_pi_apply (0 : ℤ)).aemeasurable
    (measurable_subtype_coe : Measurable ((↑) : Circle → ℂ)).aestronglyMeasurable).trans h

private abbrev SignAlphabet := ProfiniteInt × Disk 1 × Disk 1

private def arithmeticSigns : Path SignAlphabet := fun h =>
  ((h : ProfiniteInt), ⟨extend liouvilleValue h, by
    simpa [Metric.mem_closedBall, dist_eq_norm] using liouville_norm h⟩,
    ⟨extend moebiusValue h, by
    simpa [Metric.mem_closedBall, dist_eq_norm] using moebius_norm h⟩)

private def signRead (masked : Bool) (p : SignAlphabet) : ℂ :=
  if masked then (p.2.2 : ℂ) else (p.2.1 : ℂ)

private def signWeight (masked : Bool) (z : ProfiniteInt) : ℂ :=
  if masked then squarefreeMask z else 1

private def signTag (p : SignAlphabet) : Circle := complexPhase (p.2.1 : ℂ)

private theorem translate_at_zero (z : ProfiniteInt) : translate 0 z = z := by
  change z + ((0 : ℤ) : ProfiniteInt) = z
  simp

private theorem continuous_residuePath : Continuous profiniteResiduePath :=
  continuous_pi fun h => continuous_translate h

private theorem cap_translate (n : ℕ) (h : ℤ) :
    ((n : ProfiniteInt) + (h : ProfiniteInt)) = (((n : ℤ) + h : ℤ) : ProfiniteInt) := by
  push_cast
  rfl

private theorem signsObserver {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (hT : Continuous T) (hzero : Dynamics.coverEntropy T univ = 0)
    (φ : Y → ℂ) (hφ : Continuous φ) (y : Y) (masked : Bool) :
    Tendsto (weightedAverage T φ y (if masked then moebiusValue else liouvilleValue)) atTop (𝓝 0) := by
  have hread : Continuous (signRead masked) := by
    cases masked <;> exact continuous_subtype_val.comp (by fun_prop)
  have hrow : signRead masked ∘ arithmeticSigns =
      extend (if masked then moebiusValue else liouvilleValue) := by cases masked <;> rfl
  apply average_zero_of_limits T φ hφ y _ arithmeticSigns _ hread hrow
  intro R N b μ hb hμ
  let D := Path (SignAlphabet × Disk R)
  let m (x : D) : ProfiniteInt × Path (ℂ × ℂ) :=
    ((x 0).1.1, fun h => ((x h).1.2.1, (x h).1.2.2))
  let z (x : D) : Path ProfiniteInt := fun h => (x h).1.1
  have hm : Continuous m := by dsimp [m]; fun_prop
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hmEmp (j : ℕ) :
      (empiricalLaw (pairPaths arithmeticSigns b) (N j)).map m = pairedEmpiricalLaw (N j) := by
    simp only [ShiftLimits.ProcessSpec.empiricalLaw]
    rw [probability_map_comp _ (measurable_of_countable _) hm.measurable]
    rfl
  have hmarg : μ.map m = signSampleLaw.map limitObservation := by
    refine tendsto_nhds_unique ?_ (Chowla.jointLimit.comp (tendsto_atTop.mpr fun k =>
        (tendsto_atTop.mp hμ.1 k.val).mono fun j hj => hj))
    simpa only [Function.comp_def, hmEmp] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hm
  have hresEmp (j : ℕ) :
      (empiricalLaw (pairPaths arithmeticSigns b) (N j)).map z =
        ((empiricalLaw (pairPaths arithmeticSigns b) (N j)).map m).map (profiniteResiduePath ∘ Prod.fst) := by
    simp only [ShiftLimits.ProcessSpec.empiricalLaw]
    have hp : Continuous (profiniteResiduePath ∘
        (Prod.fst : ProfiniteInt × Path (ℂ × ℂ) → ProfiniteInt)) :=
      continuous_residuePath.comp continuous_fst
    rw [probability_map_comp _ (measurable_of_countable _) hz.measurable,
      probability_map_comp _ (measurable_of_countable _) hm.measurable,
      probability_map_comp _ (measurable_of_countable _) hp.measurable]
    congr 1
    funext n h
    exact (cap_translate n h).symm
  have hp : Continuous (profiniteResiduePath ∘
      (Prod.fst : ProfiniteInt × Path (ℂ × ℂ) → ProfiniteInt)) :=
    (continuous_pi fun h => continuous_id.add continuous_const).comp continuous_fst
  have hres : μ.map z = profiniteResidueLaw := by
    have he : (μ.map m).map (profiniteResiduePath ∘ Prod.fst) = profiniteResidueLaw := by
      rw [hmarg, probability_map_comp _ measurable_limitObservation hp.measurable]
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (residueHaar.prod (iid fairSign : Measure (Path Circle))).map
        (profiniteResiduePath ∘ Prod.fst) = residueHaar.map profiniteResiduePath
      rw [← Measure.map_map continuous_residuePath.measurable measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    apply tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hz)
    rw [← he]
    have hcont := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hm) hp
    simpa only [← hresEmp] using hcont
  let tagMap (q : ProfiniteInt × Path (ℂ × ℂ)) : Path Circle :=
    fun h => complexPhase (q.2 h).1
  have htagMap : Measurable tagMap := Measurable.of_eval fun h =>
    (measurable_complexPhase.comp measurable_fst).comp
      ((measurable_pi_apply h).comp measurable_snd)
  have htag : μ.map (fun x h => signTag (x h).1) = iid fairSign := by
    change μ.map (tagMap ∘ m) = _
    rw [← probability_map_comp μ hm.measurable htagMap, hmarg,
      probability_map_comp _ measurable_limitObservation htagMap]
    have he : tagMap ∘ limitObservation = Prod.snd := by
      funext x h
      exact complexPhase_coe _
    rw [he]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (residueHaar.prod (iid fairSign : Measure (Path Circle))).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hw : Measurable (signWeight masked) := by
    cases masked
    · exact measurable_const
    · exact measurable_mask
  let good (q : ProfiniteInt × Path (ℂ × ℂ)) : Prop :=
    (if masked then (q.2 0).2 else (q.2 0).1) =
      (complexPhase (q.2 0).1 : ℂ) * signWeight masked q.1
  have hgood : MeasurableSet {q | good q} := by
    apply measurableSet_eq_fun
    · cases masked <;> fun_prop
    · exact (measurable_subtype_coe.comp (measurable_complexPhase.comp
        (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)))).mul
        (hw.comp measurable_fst)
  have hae : ∀ᵐ q ∂(μ.map m : Measure _), good q := by
    rw [hmarg, ProbabilityMeasure.toMeasure_map, ae_map_iff measurable_limitObservation.aemeasurable hgood]
    refine Eventually.of_forall fun x => ?_
    have hzero' : translate 0 x.1 = x.1 := translate_at_zero _
    cases masked <;> simp [good, limitObservation, hzero', complexPhase_coe, signWeight]
  have hf : ∀ᵐ x ∂μ.toMeasure,
      signRead masked (x 0).1 = (signTag (x 0).1 : ℂ) * signWeight masked (x 0).1.1 := by
    rw [ProbabilityMeasure.toMeasure_map] at hae
    exact ae_of_ae_map hm.measurable.aemeasurable hae
  exact centered_joint_integral μ (ShiftLaws.stationary _ _ _ hμ) Prod.fst measurable_fst
    signTag (measurable_complexPhase.comp (by fun_prop)) fairSign htag hres
    (observer_entropy T hT hzero φ hφ y N _ b μ hb hμ) fairSign_centered _ _ hw hf

theorem liouvilleMoebius : liouvilleMoebiusStatement := by
  intro Y _ _ T hT hzero φ hφ y
  exact ⟨signsObserver T hT hzero φ hφ y false, signsObserver T hT hzero φ hφ y true⟩


open FinitePhaseSpec (badPrimes ExceptionalPower)
open ResidueSpec (ModelCharacter localFactor)
open PhaseModelSpec (MarkedPhaseSample phaseModelMarkedLaw liftMarkedPhase
  poweredPhaseMarkedLaw poweredPhaseWord)
open RadialSpec (radialRadius AdmissibleRadial)
open ShiftLimits.LiftingSpec (uniformRoots rootSection)
open private liftMarkedPhase_as_sample selectMarkedRoots selectRoots measurable_selectMarkedRoots
  measurable_localFactor from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
open private phase_factorization radial_centre_zero norm_eq_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FinitePhase
open private uniformOn_fin_eq from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties
open scoped ENNReal

private theorem uniformRoots_centered (e : Positive) (he : 1 < e.val) :
    (∫ c : Circle, (c : ℂ) ∂(uniformRoots e : Measure Circle)) = 0 := by
  let δ : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩
  have hl : (ShiftLimits.liftLaw e δ : Measure Circle) = (uniformRoots e : Measure Circle) := by
    change (Measure.dirac 1).bind (ShiftLimits.rootKernel e) = _
    rw [Measure.dirac_bind (ShiftLimits.rootKernel e).measurable,
      ShiftLimits.rootKernel_uniform e 1 1 (one_pow _)]
    symm
    change (uniformOn (univ : Set (Fin e.val))).map (ShiftLimits.rootOfUnity e) = _
    rw [uniformOn_fin_eq, Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
    simp [Measure.map_dirac' (measurable_of_countable (ShiftLimits.rootOfUnity e))]
  have h : ¬ (e.val : ℤ) ∣ 1 := by
    intro h
    have := Int.natCast_dvd_natCast.mp (show (e.val : ℤ) ∣ ((1 : ℕ) : ℤ) from h)
    exact (ne_of_gt he) (Nat.dvd_one.mp this)
  have hm := ShiftLimits.fourierMoment_liftLaw e δ 1
  rw [ite_eq_right h] at hm
  simpa only [ShiftLimits.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, zpow_one, hl] using hm

private def rootCarrier (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle)
    (z : ProfiniteInt) : Circle :=
  rootSection e (localFactor χ w z * η)

private theorem measurable_rootCarrier (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle) :
    Measurable (rootCarrier e χ w η) :=
  (ShiftLimits.measurable_rootSection e).comp ((measurable_localFactor χ w).mul measurable_const)

private def fixedRootSample (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle)
    (p : ProfiniteInt × Path Circle) : ProfiniteInt × Path Circle :=
  (p.1, fun h => rootCarrier e χ w η (translate h p.1) * p.2 h)

private theorem measurable_fixedRootSample (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle) :
    Measurable (fixedRootSample e χ w η) :=
  measurable_fst.prodMk (Measurable.of_eval fun h =>
    ((measurable_rootCarrier e χ w η).comp
      ((continuous_translate h).measurable.comp measurable_fst)).mul
      ((measurable_pi_apply h).comp measurable_snd))

set_option maxHeartbeats 600000 in
private theorem fixed_model_without_position (e : Positive) (χ : ModelCharacter) (w : Phase)
    (η : Circle) :
    ((phaseModelMarkedLaw (.fixed e χ w 0 η)).map (fun x => (x.1, x.2.2))).toMeasure =
      (residueHaar.prod (iid (uniformRoots e) : Measure (Path Circle))).map
        (fixedRootSample e χ w η) := by
  let P := PolynomialSpec.unitIntervalUniform
  let L : ProfiniteInt × ℝ → MarkedPhaseSample :=
    fun x => (x.1, x.2, fun h => localFactor χ w (translate h x.1) * η)
  have hL : Measurable L := measurable_fst.prodMk (measurable_snd.prodMk
    (Measurable.of_eval fun h =>
      ((measurable_localFactor χ w).comp ((continuous_translate h).measurable.comp measurable_fst)).mul
        measurable_const))
  let M := poweredPhaseMarkedLaw χ w (PolynomialSpec.fixedPhasePositionLaw 0 η)
    (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure Circle)
  have hM : M.toMeasure = (residueHaar.prod P.toMeasure).map L := by
    let F : ℝ → ℝ × Path Circle := fun t => (t, PolynomialSpec.fixedPhasePath 0 η t)
    have hF : Measurable F := by
      change Measurable (fun t : ℝ => (t, fun _ : ℤ => η * Circle.exp (0 * Real.log t)))
      simp only [zero_mul, Circle.exp_zero, mul_one]
      exact measurable_id.prodMk measurable_const
    let A : ℝ → (ℝ × Path Circle) × Path Circle := fun u => (F u, 1)
    have hA : Measurable A := hF.prodMk measurable_const
    have hAP : P.toMeasure.map A =
        ((PolynomialSpec.fixedPhasePositionLaw 0 η).toMeasure).prod (Measure.dirac (fun _ : ℤ => (1 : Circle))) := by
      change P.toMeasure.map A = (P.toMeasure.map F).prod (Measure.dirac (fun _ : ℤ => (1 : Circle)))
      rw [Measure.prod_dirac, Measure.map_map (by fun_prop) hF]
      rfl
    let J : ProfiniteInt × ℝ → ProfiniteInt × ((ℝ × Path Circle) × Path Circle) :=
      Prod.map id A
    have hJ : Measurable J := measurable_id.prodMap hA
    have hsource : (residueHaar.prod P.toMeasure).map J =
        residueHaar.prod ((PolynomialSpec.fixedPhasePositionLaw 0 η).toMeasure.prod (Measure.dirac (fun _ : ℤ => (1 : Circle)))) := by
      rw [← hAP, ← Measure.map_prod_map _ _ measurable_id hA, Measure.map_id]
    change (residueHaar.prod ((PolynomialSpec.fixedPhasePositionLaw 0 η).toMeasure.prod
      (Measure.infinitePi fun _ : ℤ => Measure.dirac (1 : Circle)))).map _ = _
    rw [Measure.infinitePi_dirac (fun _ : ℤ => (1 : Circle)), ← hsource,
      Measure.map_map (ComplexShiftLimits.measurablePoweredPhaseSample χ w) hJ]
    apply congrArg (fun f : (ProfiniteInt × ℝ) → MarkedPhaseSample =>
      (residueHaar.prod P.toMeasure).map f)
    funext x
    refine Prod.ext rfl (Prod.ext rfl (funext fun h => ?_))
    change localFactor χ w (translate h x.1) * (η * Circle.exp (0 * Real.log x.2)) * 1 =
      localFactor χ w (translate h x.1) * η
    simp
  change ((liftMarkedPhase e M).map _).toMeasure = _
  rw [ProbabilityMeasure.toMeasure_map, liftMarkedPhase_as_sample,
    Measure.map_map (measurable_fst.prodMk measurable_snd.snd) (measurable_selectMarkedRoots e), hM]
  let ν : Measure (Path Circle) := iid (uniformRoots e)
  have hmaps : ((residueHaar.prod P.toMeasure).map L).prod ν =
      ((residueHaar.prod P.toMeasure).prod ν).map (Prod.map L id) := by
    rw [← Measure.map_prod_map _ _ hL measurable_id, Measure.map_id]
  rw [hmaps, Measure.map_map ((measurable_fst.prodMk measurable_snd.snd).comp
    (measurable_selectMarkedRoots e)) (hL.prodMap measurable_id)]
  let drop : (ProfiniteInt × ℝ) × Path Circle → ProfiniteInt × Path Circle :=
    Prod.map Prod.fst id
  have hdrop : Measurable drop := measurable_fst.prodMap measurable_id
  have hlaw : ((residueHaar.prod P.toMeasure).prod ν).map drop = residueHaar.prod ν := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_fst_prod,
      Measure.map_id, measure_univ, one_smul]
  rw [← hlaw, Measure.map_map (measurable_fixedRootSample e χ w η) hdrop]
  rfl

private abbrev FiniteAlphabet := ProfiniteInt × Circle × Disk 1

private def finiteRow (f : Positive → ℂ) (hf : ∀ h, ‖extend f h‖ ≤ 1) :
    Path FiniteAlphabet := fun h =>
  ((h : ProfiniteInt), (FinitePhaseSpec.phaseExtension f).circleExtend h,
    ⟨extend f h, by simpa [Metric.mem_closedBall, dist_eq_norm] using hf h⟩)

/-- Adjoin the modulus at the same residue as the unmasked phase. -/
private theorem arithmetic_finite_marginal (f : Positive → ℂ)
    (hf : IsCompletelyMultiplicative f) (hn : ∃ n, f n ≠ 0) (k : Positive)
    (hk : ∀ n, f n ≠ 0 → f n ^ k.val = 1)
    (hs : Summable fun p : badPrimes f => (p.val.val : ℝ)⁻¹)
    (N : ℕ → Positive) (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle)
    (hμ : IsMarkedShiftLimitAlong (fun _ => (FinitePhaseSpec.phaseExtension f).circleExtend) N
      (phaseModelMarkedLaw (.fixed e χ w 0 η))) :
    Tendsto (fun j => (uniformPrefix (N j)).map fun n : ℕ =>
      ((n : ProfiniteInt), fun h : ℤ =>
        ((FinitePhaseSpec.phaseExtension f).circleExtend ((n : ℤ) + h), extend f ((n : ℤ) + h))))
      atTop (𝓝 ((phaseModelMarkedLaw (.fixed e χ w 0 η)).map (fun x =>
        (x.1, fun h => (x.2.2 h,
          (radialRadius (badPrimes f) (fun _ => 0) (translate h x.1) : ℂ) * (x.2.2 h : ℂ)))))) := by
  classical
  let B := badPrimes f
  let g := FinitePhaseSpec.phaseExtension f
  let M := phaseModelMarkedLaw (.fixed e χ w 0 η)
  let swap : MarkedPhaseSample → Path Circle × ProfiniteInt := fun x => (x.2.2, x.1)
  have hswap : Continuous swap := by dsimp [swap]; fun_prop
  let x (_ n : ℕ) := shiftedRow g.circleExtend n
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hswap
  change Tendsto (fun j => (markedEmpiricalLaw g.circleExtend (N j)).map swap)
    atTop (𝓝 (M.map swap)) at hlim
  have hl : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 (M.map swap)) := by
    simpa only [ShiftSpec.markedEmpiricalLaw,
      probability_map_comp _ (measurable_of_countable _) hswap.measurable, Function.comp_def, x, swap] using hlim
  have ha : AdmissibleRadial B (fun _ => 0) := ⟨by simpa [one_div] using hs, by simp⟩
  have hd : RadialLimitSpec.HasRadialData (fun n => ‖f n‖) B (fun _ => 0) := by
    intro p
    by_cases hp : p ∈ B
    · rw [dite_eq_left hp]
      exact norm_eq_zero.mpr hp
    · rw [dite_eq_right hp, Real.exp_zero]
      exact norm_eq_one (hk _ hp)
  have hnorm : IsCompletelyMultiplicative (fun n => ‖f n‖) := fun m n => by
    change ‖f (m * n)‖ = ‖f m‖ * ‖f n‖
    rw [hf m n, norm_mul]
  letI : PolishSpace Circle := (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  have hr := RadialLimit.adjoinRadial N x (M.map swap) (fun n => ‖f n‖) B
    (fun _ => 0) hnorm hd ha hμ.1 hl
  let read (v : (Path Circle × ProfiniteInt) × Path (ℝ × ℝ)) :
      ProfiniteInt × Path (Circle × ℂ) :=
    (v.1.2, fun h => (v.1.1 h, ((v.2 h).2 : ℂ) * (v.1.1 h : ℂ)))
  have hread : Continuous read := by
    refine continuous_fst.snd.prodMk (continuous_pi fun h => ?_)
    have hc := (continuous_apply h).comp (continuous_fst.fst :
      Continuous (fun v : (Path Circle × ProfiniteInt) × Path (ℝ × ℝ) => v.1.1))
    exact hc.prodMk ((Complex.continuous_ofReal.comp ((continuous_apply h).comp continuous_snd).snd).mul
      (continuous_subtype_val.comp hc))
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr hread
  let rad (p : Path Circle × ProfiniteInt) := (p, RadialLimitSpec.radialObservation B (fun _ => 0) p.2)
  have hrad : Measurable rad := measurable_id.prodMk (Measurable.of_eval fun h =>
    ((ComplexShiftLimits.measurableRadialMask B).prodMk
      (ComplexShiftLimits.measurableRadialRadius B (fun _ => 0))).comp
      ((continuous_translate h).measurable.comp measurable_snd))
  change Tendsto (fun j => ((uniformPrefix (N j)).map _).map read) atTop
    (𝓝 (((M.map swap).map rad).map read)) at ht
  rw [probability_map_comp _ hrad hread.measurable,
    probability_map_comp _ hswap.measurable (hread.measurable.comp hrad)] at ht
  simp only [probability_map_comp _ (measurable_of_countable _) hread.measurable] at ht
  refine ht.congr fun j => ?_
  congr 1
  funext n
  refine Prod.ext rfl (funext fun h => Prod.ext rfl ?_)
  let i : ℤ := (n : ℤ) + h
  change ((RadialLimitSpec.normalizedObservation (fun n => ‖f n‖) B (fun _ => 0)
      (N j) i).2 : ℂ) * (g.circleExtend i : ℂ) = extend f i
  by_cases hi : 0 < i
  · simpa [RadialLimitSpec.normalizedObservation, ShiftSpec.extend, hi, radial_centre_zero,
      ShiftLimits.Phase.circleExtend, B, g] using (phase_factorization f hf hn k hk
        ⟨i.toNat, by omega⟩).symm
  · have hz : i.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    simp [RadialLimitSpec.normalizedObservation, ShiftSpec.extend, hi, ShiftLimits.Phase.circleExtend, hz]

private theorem finiteZeroObserver {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (φ : Y → ℂ) (hφ : Continuous φ) (y : Y) (f : Positive → ℂ)
    (hf : ∀ h, ‖extend f h‖ ≤ 1)
    (hz : IsFullShiftLimit (extend f) ComplexModelSpec.zeroComplexLaw) :
    Tendsto (weightedAverage T φ y f) atTop (𝓝 0) := by
  let a : Path (Disk 1) := fun h => ⟨extend f h, by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hf h⟩
  apply average_zero_of_limits T φ hφ y f a Subtype.val continuous_subtype_val rfl
  intro R N b μ _ hμ
  let read : Disk 1 × Disk R → ℂ := fun p => p.1
  have hc : Continuous read := continuous_subtype_val.comp continuous_fst
  have hcon := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 (continuous_sites hc)
  have he : read ∘ pairPaths a b = extend f := rfl
  simp only [map_empirical _ _ hc.measurable, he] at hcon
  have hproj : μ.map (fun x h => read (x h)) = ComplexModelSpec.zeroComplexLaw :=
    tendsto_nhds_unique hcon (hz.comp (tendsto_atTop.mpr fun k =>
      (tendsto_atTop.mp hμ.1 k.val).mono fun _ hj => hj))
  let eval (x : Path (Disk 1 × Disk R)) : Path ℂ := fun h => read (x h)
  have hev := (continuous_sites hc).measurable
  have hae : ∀ᵐ x ∂μ.toMeasure, eval x 0 = 0 := by
    have hx : ∀ᵐ x : Path ℂ ∂(μ.map eval).toMeasure, x 0 = 0 := by
      have heval : μ.map eval = ComplexModelSpec.zeroComplexLaw := hproj
      rw [heval]
      exact (ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply (0 : ℤ)) measurable_const)).mpr rfl
    rw [ProbabilityMeasure.toMeasure_map] at hx
    exact ae_of_ae_map (f := eval) hev.aemeasurable hx
  exact (integral_congr_ae (hae.mono fun x hx => show eval x 0 * _ = 0 by rw [hx, zero_mul])).trans (integral_zero _ _)

set_option maxHeartbeats 600000 in
private theorem finiteNonzeroObserver {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (hT : Continuous T) (hzero : Dynamics.coverEntropy T univ = 0)
    (φ : Y → ℂ) (hφ : Continuous φ) (y : Y) (f : Positive → ℂ)
    (hf : IsCompletelyMultiplicative f) (hn : ∃ n, f n ≠ 0) (k : Positive)
    (hk : ∀ n, f n ≠ 0 → f n ^ k.val = 1)
    (hfn : ∀ h, ‖extend f h‖ ≤ 1)
    (hs : Summable fun p : badPrimes f => (p.val.val : ℝ)⁻¹)
    (e : Positive) (he : 1 < e.val) (χ : ModelCharacter) (w : Phase) (η : Circle)
    (hmarked : ∀ (N : ℕ → Positive), Tendsto (fun j => (N j : ℕ)) atTop atTop →
      IsMarkedShiftLimitAlong (fun _ => (FinitePhaseSpec.phaseExtension f).circleExtend) N
        (phaseModelMarkedLaw (.fixed e χ w 0 η))) :
    Tendsto (weightedAverage T φ y f) atTop (𝓝 0) := by
  let read : FiniteAlphabet → ℂ := fun p => p.2.2
  let a := finiteRow f hfn
  apply average_zero_of_limits T φ hφ y f a read
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) rfl
  intro R N b μ hb hμ
  let D := Path (FiniteAlphabet × Disk R)
  let W := ProfiniteInt × Path (Circle × ℂ)
  let m (x : D) : W := ((x 0).1.1, fun h => ((x h).1.2.1, (x h).1.2.2))
  let z (x : D) : Path ProfiniteInt := fun h => (x h).1.1
  have hm : Continuous m := by dsimp [m]; fun_prop
  have hz : Continuous z := by dsimp [z]; fun_prop
  let amp (z : ProfiniteInt) : ℂ := radialRadius (badPrimes f) (fun _ => 0) z
  have hamp : Measurable amp := Complex.continuous_ofReal.measurable.comp
    (ComplexShiftLimits.measurableRadialRadius _ _)
  let attach (p : ProfiniteInt × Path Circle) : W :=
    (p.1, fun h => (p.2 h, amp (translate h p.1) * (p.2 h : ℂ)))
  have hatt : Measurable attach := measurable_fst.prodMk (Measurable.of_eval fun h =>
    let hph := (measurable_pi_apply h).comp measurable_snd
    hph.prodMk ((hamp.comp ((continuous_translate h).measurable.comp measurable_fst)).mul
      (measurable_subtype_coe.comp hph)))
  let M := phaseModelMarkedLaw (.fixed e χ w 0 η)
  let sample : ProfiniteInt × Path Circle → W := attach ∘ fixedRootSample e χ w η
  have hsample : Measurable sample := hatt.comp (measurable_fixedRootSample e χ w η)
  have hmarg : (μ.map m).toMeasure =
      (residueHaar.prod (iid (uniformRoots e) : Measure (Path Circle))).map sample := by
    have hmEmp (j : ℕ) :
        (empiricalLaw (pairPaths a b) (N j)).map m =
          (uniformPrefix (N j)).map (fun n : ℕ =>
            ((n : ProfiniteInt), fun h : ℤ =>
              ((FinitePhaseSpec.phaseExtension f).circleExtend ((n : ℤ) + h), extend f ((n : ℤ) + h)))) := by
      simp only [ShiftLimits.ProcessSpec.empiricalLaw]
      rw [probability_map_comp _ (measurable_of_countable _) hm.measurable]
      rfl
    have hlim := arithmetic_finite_marginal f hf hn k hk hs N e χ w η (hmarked N hμ.1)
    have heq : μ.map m = (M.map (fun x => (x.1, x.2.2))).map attach := by
      rw [probability_map_comp _ (measurable_fst.prodMk measurable_snd.snd) hatt]
      exact tendsto_nhds_unique (by simpa only [hmEmp] using
        ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hm) hlim
    rw [heq, ProbabilityMeasure.toMeasure_map, fixed_model_without_position,
      Measure.map_map hatt (measurable_fixedRootSample e χ w η)]
  have hp : Continuous (profiniteResiduePath ∘ (Prod.fst : W → ProfiniteInt)) :=
    (continuous_pi fun h => continuous_id.add continuous_const).comp continuous_fst
  have hresEmp (j : ℕ) : (empiricalLaw (pairPaths a b) (N j)).map z =
      ((empiricalLaw (pairPaths a b) (N j)).map m).map (profiniteResiduePath ∘ Prod.fst) := by
    simp only [ShiftLimits.ProcessSpec.empiricalLaw]
    rw [probability_map_comp _ (measurable_of_countable _) hz.measurable,
      probability_map_comp _ (measurable_of_countable _) hm.measurable,
      probability_map_comp _ (measurable_of_countable _) hp.measurable]
    congr 1
    funext n h
    exact (cap_translate n h).symm
  have hres : μ.map z = profiniteResidueLaw := by
    have heq : (μ.map m).map (profiniteResiduePath ∘ Prod.fst) = profiniteResidueLaw := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, hmarg, Measure.map_map hp.measurable hsample]
      change (residueHaar.prod (iid (uniformRoots e) : Measure (Path Circle))).map
        (profiniteResiduePath ∘ Prod.fst) = residueHaar.map profiniteResiduePath
      rw [← Measure.map_map continuous_residuePath.measurable measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    apply tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hz)
    rw [← heq]
    have hcont := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hm) hp
    simpa only [← hresEmp] using hcont
  let tag (p : FiniteAlphabet) : Circle := p.2.1 / rootCarrier e χ w η p.1
  have htag : Measurable tag :=
    measurable_snd.fst.div ((measurable_rootCarrier e χ w η).comp measurable_fst)
  let tagRead (p : W) : Path Circle := fun h =>
    (p.2 h).1 / rootCarrier e χ w η (translate h p.1)
  have htr : Measurable tagRead := Measurable.of_eval fun h =>
    (measurable_fst.comp ((measurable_pi_apply h).comp measurable_snd)).div
      ((measurable_rootCarrier e χ w η).comp ((continuous_translate h).measurable.comp measurable_fst))
  have htrsample : tagRead ∘ sample = Prod.snd := by
    funext p h
    simp [tagRead, sample, attach, fixedRootSample, mul_comm]
  let tagCode (x : D) : Path Circle := fun h => tag (x h).1
  have hgraph : ∀ᵐ x ∂μ.toMeasure, ∀ h, (x h).1.1 = translate h (x 0).1.1 := by
    have hr : ∀ᵐ p ∂profiniteResidueLaw.toMeasure, ∀ h, p h = translate h (p 0) := by
      change ∀ᵐ p ∂(residueHaar.map profiniteResiduePath), ∀ h, p h = translate h (p 0)
      have hmm : Measurable profiniteResiduePath := (continuous_pi fun h => continuous_translate h).measurable
      rw [ae_map_iff hmm.aemeasurable]
      · exact Eventually.of_forall fun p h => by
          change translate h p = translate h (translate 0 p)
          rw [translate_at_zero]
      · simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun h => measurableSet_eq_fun (measurable_pi_apply h)
          ((continuous_translate h).measurable.comp (measurable_pi_apply 0))
    have heq : μ.toMeasure.map z = profiniteResidueLaw.toMeasure := congrArg Subtype.val hres
    exact ae_of_ae_map hz.measurable.aemeasurable (heq.symm ▸ hr)
  have htagLaw : μ.map tagCode = iid (uniformRoots e) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_congr (g := tagRead ∘ m)
      (hgraph.mono fun p hp => funext fun h => by simp [tagRead, tagCode, tag, m, hp h]),
      ← Measure.map_map htr hm.measurable, ← ProbabilityMeasure.toMeasure_map, hmarg,
      Measure.map_map htr hsample, htrsample, Measure.map_snd_prod, measure_univ, one_smul]
  let coeff (q : ProfiniteInt) : ℂ := (rootCarrier e χ w η q : ℂ) * amp q
  have hcoeff : Measurable coeff :=
    (measurable_subtype_coe.comp (measurable_rootCarrier e χ w η)).mul hamp
  let good (q : W) : Prop := (q.2 0).2 = (tagRead q 0 : ℂ) * coeff q.1
  have hgood : MeasurableSet {q | good q} :=
    measurableSet_eq_fun (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
      ((measurable_subtype_coe.comp ((measurable_pi_apply 0).comp htr)).mul (hcoeff.comp measurable_fst))
  have hae : ∀ᵐ p ∂(μ.map m).toMeasure, good p := by
    rw [hmarg, ae_map_iff hsample.aemeasurable hgood]
    refine Eventually.of_forall fun p => ?_
    have ht0 : translate 0 p.1 = p.1 := translate_at_zero _
    change amp (translate 0 p.1) * ((rootCarrier e χ w η (translate 0 p.1) * p.2 0 : Circle) : ℂ) =
      ((tagRead ∘ sample) p 0 : ℂ) * coeff p.1
    rw [htrsample, ht0, Circle.coe_mul]
    simp only [coeff]
    ring
  have hp : ∀ᵐ p ∂μ.toMeasure, good (m p) := by
    rw [ProbabilityMeasure.toMeasure_map] at hae
    exact ae_of_ae_map hm.measurable.aemeasurable hae
  have hfact : ∀ᵐ p ∂μ.toMeasure, read (p 0).1 = (tag (p 0).1 : ℂ) * coeff (p 0).1.1 := by
    filter_upwards [hp] with p hp
    change ((p 0).1.2.2 : ℂ) =
      (((p 0).1.2.1 / rootCarrier e χ w η (translate 0 (p 0).1.1) : Circle) : ℂ) *
        coeff (p 0).1.1 at hp
    rwa [translate_at_zero] at hp
  exact centered_joint_integral μ (ShiftLaws.stationary _ _ _ hμ) Prod.fst measurable_fst
    tag htag (uniformRoots e) htagLaw hres (observer_entropy T hT hzero φ hφ y N _ b μ hb hμ)
    (uniformRoots_centered e he) read coeff hcoeff hfact

theorem finiteValued : finiteValuedStatement := by
  classical
  intro Y _ _ T hT hzero φ hφ y f hf hfin e hie he
  obtain ⟨k, hk⟩ := FinitePhase.rootsOfUnity f hf hfin
  have hfn (h : ℤ) : ‖extend f h‖ ≤ 1 := by
    by_cases hh : 0 < h
    · simp only [ShiftSpec.extend, dite_eq_left hh]
      by_cases hz : f ⟨h.toNat, by omega⟩ = 0
      · simp [hz]
      · rw [norm_eq_one (hk _ hz)]
    · simp [ShiftSpec.extend, hh]
  by_cases hn : ∃ n, f n ≠ 0
  · by_cases hs : Summable (fun p : badPrimes f => (p.val.val : ℝ)⁻¹)
    · obtain ⟨r, χ, w, η, _, hir, _, _, hmarked, _⟩ := FinitePhase.nonzeroLimit f hf hfin hn hs
      have hr : r = e := Subtype.ext (hir.unique hie)
      subst r
      exact finiteNonzeroObserver T hT hzero φ hφ y f hf hn k hk hfn hs e he χ w η hmarked
    · have hdiv : BadPrimesSpec.DivergentBadPrimes f := by
        intro h
        apply hs
        apply (summable_subtype_iff_indicator (s := badPrimes f)
          (f := fun p : Nat.Primes => (p.val : ℝ)⁻¹)).2
        convert h using 1
        ext p
        simp [badPrimes, Set.indicator]
        rfl
      exact finiteZeroObserver T φ hφ y f hfn (FinitePhase.zeroLimit f hf (Or.inr hdiv)).1
  · push Not at hn
    exact finiteZeroObserver T φ hφ y f hfn (FinitePhase.zeroLimit f hf (Or.inl hn)).1


end
end ComplexShiftLimits.Orthogonality
