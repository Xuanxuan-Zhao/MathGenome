import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ErgodicComponents
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MeanProjection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CompactTests

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal Topology

namespace ComplexShiftLimits.ErgodicComponents

open Specs (GeneratesInvariant TestFamily)
open MeanProjection (invariantField koopman)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

abbrev componentLaw : Specs.ComponentLaw := Specs.componentLawValue

noncomputable abbrev componentDistribution : Specs.ComponentDistribution :=
  Specs.componentDistributionValue

abbrev hasAtom : Specs.HasAtom := Specs.hasAtomValue

private theorem continuous_integral_map
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] :
    Continuous (fun f : C(X, ℂ) => ∫ x, f x ∂ν) := by
  have h := (continuous_integral (μ := ν) (G := ℂ)).comp
    (ContinuousMap.toLp 1 ν ℝ : C(X, ℂ) →L[ℝ] Lp ℂ 1 ν).continuous
  convert h using 1
  funext f
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 1) ν f).symm

/-- Pull back a single sequence of continuous tests along a Borel embedding into Cantor space. -/
theorem countableTests : Specs.CountableTests := by
  intro Ω mΩ hΩ
  let X := ℕ → Bool
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨e, hem, hei⟩ := measurable_injection_nat_bool_of_countablySeparated Ω
  have he : MeasurableEmbedding e := hem.measurableEmbedding hei
  obtain ⟨a, ha⟩ := CompactTests.separableTests X ℂ
  refine ⟨fun n x => a n (e x), fun n => ⟨(a n).continuous.measurable.comp hem,
    ‖a n‖, fun x => ContinuousMap.norm_coe_le_norm _ _⟩, ?_, ?_⟩
  · intro ν hν
    let : IsProbabilityMeasure (ν.map e) := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 hν
    have hpres : MeasurePreserving e ν (ν.map e) := ⟨hem, rfl⟩
    let J := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) e hpres
    have hJ : Surjective (J : Lp ℂ 2 (ν.map e) → Lp ℂ 2 ν) := by
      intro z
      obtain ⟨z₀, hz₀, heq⟩ := Lp.aestronglyMeasurable z
      obtain ⟨w, hw, hwe⟩ := he.exists_measurable_extend hz₀.measurable (fun _ => inferInstance)
      have hwLp : MemLp w 2 (ν.map e) :=
        he.memLp_map_measure_iff.mpr (hwe.symm ▸ (Lp.memLp z).ae_eq heq)
      refine ⟨hwLp.toLp w, Lp.ext ?_⟩
      change (Lp.compMeasurePreserving e hpres (hwLp.toLp w) : Ω → ℂ) =ᵐ[ν] z
      rw [Lp.toLp_compMeasurePreserving]
      exact (MemLp.coeFn_toLp _).trans (hwe.eventuallyEq.trans heq.symm)
    let L := (ContinuousMap.toLp 2 (ν.map e) ℝ : C(X, ℂ) →L[ℝ] Lp ℂ 2 (ν.map e))
    have hL : DenseRange L := CompactTests.continuousL2 X ℂ (ν.map e)
    have hD := (hJ.denseRange.comp hL J.continuous).comp ha (J.continuous.comp L.continuous)
    have haLp (n : ℕ) : MemLp (a n) 2 (ν.map e) :=
      (Lp.memLp (L (a n))).ae_eq (ContinuousMap.coeFn_toLp (𝕜 := ℝ) _ _)
    refine ⟨fun n => (haLp n).comp_measurePreserving hpres, ?_⟩
    convert hD using 1
    funext n
    have hLa : L (a n) = (haLp n).toLp (a n) := Lp.ext
      ((ContinuousMap.coeFn_toLp (𝕜 := ℝ) _ _).trans (MemLp.coeFn_toLp _).symm)
    change _ = Lp.compMeasurePreserving e hpres (L (a n))
    rw [hLa, Lp.toLp_compMeasurePreserving]
    rfl
  · intro ν η hν hη h
    let : IsProbabilityMeasure (ν.map e) := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 hν
    let : IsProbabilityMeasure (η.map e) := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 hη
    apply he.map_injective
    have hall (b : C(X, ℂ)) : ∫ x, b x ∂ν.map e = ∫ x, b x ∂η.map e := by
      apply (isClosed_eq (continuous_integral_map (ν.map e))
        (continuous_integral_map (η.map e))).closure_subset_iff.mpr ?_ (ha b)
      rintro _ ⟨n, rfl⟩
      change ∫ x, a n x ∂ν.map e = ∫ x, a n x ∂η.map e
      rw [integral_map hem.aemeasurable (a n).continuous.measurable.aestronglyMeasurable,
        integral_map hem.aemeasurable (a n).continuous.measurable.aestronglyMeasurable]
      exact h n
    apply CompactTests.continuousDetermines X
    intro b
    let c : C(X, ℂ) := ⟨fun x => (b x : ℂ), Complex.continuous_ofReal.comp b.continuous⟩
    have hc := congrArg Complex.re (hall c)
    simpa [c, integral_complex_ofReal] using hc

/-- The projected tests generate the field because it is enough to recover its indicators in L². -/
theorem projectedTestsGenerate : Specs.ProjectedTestsGenerate := by
  intro Ω mΩ μ hμ T hT f hf hd
  let K := (koopman hT).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  let P := K.starProjection
  have hK : K = lpMeas ℂ ℂ (invariantField μ T) 2 μ := MeanProjection.fixedSubspace hT
  have hmem (n : ℕ) : AEStronglyMeasurable[invariantField μ T] (P ((hf n).toLp (f n))) μ := by
    apply (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℂ)).mp
    rw [← hK]
    exact K.starProjection_apply_mem _
  choose g hg heq using hmem
  let v : Ω → ℕ → ℂ := fun x n => g n x
  have hv : Measurable[invariantField μ T] v := by
    let : MeasurableSpace Ω := invariantField μ T
    exact Measurable.of_eval fun n => (hg n).measurable
  let m := MeasurableSpace.comap v inferInstance
  let : MeasurableSpace Ω := mΩ
  have hle : invariantField μ T ≤ mΩ := MeanProjection.invariantField_le
  have hm : m ≤ mΩ := (@Measurable.comap_le Ω (ℕ → ℂ) (invariantField μ T) _ v hv).trans hle
  have hclosed : IsClosed {z : Lp ℂ 2 μ | AEStronglyMeasurable[m] z μ} :=
    isClosed_aestronglyMeasurable hm
  have hmproj (z : Lp ℂ 2 μ) : AEStronglyMeasurable[m] (P z) μ := by
    apply (hclosed.preimage P.continuous).closure_subset_iff.mpr ?_ (hd z)
    rintro _ ⟨n, rfl⟩
    have hcoord : Measurable[m] (g n) :=
      (measurable_pi_apply n).comp (show Measurable[m] v from fun s hs => ⟨s, hs, rfl⟩)
    exact ⟨g n, hcoord.stronglyMeasurable, heq n⟩
  refine ⟨g, fun n => (heq n).symm, hv.eventuallyMeasurable, ?_⟩
  intro A hA
  have hAm : MeasurableSet A := hle A hA
  let z : Lp ℂ 2 μ := indicatorConstLp 2 hAm (measure_ne_top μ A) 1
  have hz : z ∈ K := by
    rw [hK]
    exact mem_lpMeas_indicatorConstLp hle hA (measure_ne_top μ A)
  have hz' := hmproj z
  change AEStronglyMeasurable[m] (K.starProjection z) μ at hz'
  rw [K.starProjection_eq_self_iff.mpr hz] at hz'
  obtain ⟨w, hw, hzw⟩ := hz'
  let A' := w ⁻¹' ({1} : Set ℂ)
  have hA' : MeasurableSet[m] A' := hw.measurable (measurableSet_singleton _)
  obtain ⟨B, hB, hBA⟩ := hA'
  refine ⟨B, hB, ?_⟩
  change A =ᵐ[μ] v ⁻¹' B
  rw [hBA]
  have hzA : (z : Ω → ℂ) =ᵐ[μ] A.indicator (fun _ => 1) := indicatorConstLp_coeFn
  filter_upwards [hzA.symm.trans hzw] with x hx
  by_cases hxA : x ∈ A <;> simp [A', ← hx, hxA]

private theorem invariantVersion
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {v : Ω → V}
    (hv : EventuallyMeasurable (invariantField μ T) (ae μ) v) :
    ∃ w : Ω → V, Measurable[invariantField μ T] w ∧ v =ᵐ[μ] w ∧
      v ∘ T =ᵐ[μ] v := by
  obtain ⟨w, hw, hvw⟩ :=
    (CountableFactors.measurableVersion μ (invariantField μ T) v).mp hv
  have hwT : w ∘ T =ᵐ[μ] w := by
    apply EventuallyEq.of_forall_separating_preimage MeasurableSet
    intro A hA
    exact (MeanProjection.measurableSet_invariantField.mp (hw hA)).2
  exact ⟨w, hw, hvw, (hT.quasiMeasurePreserving.ae_eq_comp hvw).trans (hwT.trans hvw.symm)⟩

private theorem aeOnComponents
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → V} (hv : AEMeasurable v μ)
    {κ : Kernel V Ω} [IsMarkovKernel κ] (hk : Disintegrates μ v id κ)
    {p : Ω → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ b ∂μ.map v, ∀ᵐ x ∂κ b, p x := by
  have hmap : IsProbabilityMeasure (μ.map v) := (Measure.isProbabilityMeasure_map_iff hv).2 inferInstance
  have hs : ((μ.map v) ⊗ₘ κ).snd = μ := by
    rw [hk, Measure.snd_map_prodMk₀ hv measurable_id.aemeasurable, Measure.map_id]
  rw [Measure.snd_compProd] at hs
  rw [← hs] at hp
  exact Measure.ae_ae_of_ae_bind κ.aemeasurable hp

private theorem factorsThroughGenerator
    {Ω V Z : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Z]
    [StandardBorelSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} {v : Ω → V}
    (hv : GeneratesInvariant μ T v) {f : Ω → Z}
    (hf : EventuallyMeasurable (invariantField μ T) (ae μ) f) :
    ∃ g : V → Z, Measurable g ∧ f =ᵐ[μ] g ∘ v := by
  apply (CountableFactors.factorization μ v f).mp
  intro A hA
  obtain ⟨B, hB, hAB⟩ := hf hA
  obtain ⟨C, hC, hBC⟩ := hv.2 B hB
  exact ⟨v ⁻¹' C, ⟨C, hC, rfl⟩, hAB.trans hBC⟩

private theorem preservingOnComponents
    {Ω V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {v : Ω → V} (hv : AEMeasurable v μ) (hvT : v ∘ T =ᵐ[μ] v)
    {κ : Kernel V Ω} [IsMarkovKernel κ] (hk : Disintegrates μ v id κ) :
    ∀ᵐ b ∂μ.map v, MeasurePreserving T (κ b) (κ b) := by
  let : IsMarkovKernel (κ.map T) := Kernel.IsMarkovKernel.map κ hT.measurable
  have hm : Disintegrates μ v id (κ.map T) := by
    unfold Disintegrates at hk ⊢
    rw [Measure.compProd_map hT.measurable, hk,
      AEMeasurable.map_map_of_aemeasurable
        ((measurable_id.prodMap hT.measurable).aemeasurable)
        (hv.prodMk measurable_id.aemeasurable)]
    calc
      _ = μ.map (fun x => (v (T x), id (T x))) :=
        Measure.map_congr (hvT.symm.prodMk EventuallyEq.rfl)
      _ = μ.map (fun x => (v x, id x)) := by
        have hp : AEMeasurable (fun x => (v x, id x)) (μ.map T) := by
          rw [hT.map_eq]
          exact hv.prodMk measurable_id.aemeasurable
        change μ.map ((fun x => (v x, id x)) ∘ T) = _
        rw [← hp.map_map_of_aemeasurable hT.aemeasurable, hT.map_eq]
  filter_upwards [ConditionalLaws.uniqueness μ v id (κ.map T) κ hv
    measurable_id.aemeasurable hm hk] with b hb
  exact ⟨hT.measurable, (Kernel.map_apply _ hT.measurable _).symm.trans hb⟩

theorem invariantObservablesConstant : Specs.InvariantObservablesConstant := by
  intro Ω V Z _ _ _ _ _ _ μ hμ T hT v κ hκ hv hk f hf
  obtain ⟨w, hw, hvw, _⟩ := invariantVersion hT hv.1
  have hwm := hw.mono MeanProjection.invariantField_le le_rfl
  have hvm := hwm.aemeasurable.congr hvw.symm
  obtain ⟨g, hg, hfg⟩ := factorsThroughGenerator hv hf
  have hwlaw : Disintegrates μ w id κ := by
    unfold Disintegrates at hk ⊢
    have heq : (fun x => (v x, id x)) =ᵐ[μ] fun x => (w x, id x) :=
      hvw.mono fun _ hx => Prod.ext hx rfl
    rw [← Measure.map_congr hvw, ← Measure.map_congr heq]
    exact hk
  have hcon := ConditionalLaws.fibreConcentration μ w κ hwm hwlaw
  rw [← Measure.map_congr hvw] at hcon
  refine ⟨g, hg, ?_⟩
  filter_upwards [hcon, aeOnComponents hvm hk (hfg.trans (hvw.fun_comp g))] with b hb heq
  have hfull : ∀ᵐ x ∂κ b, w x = b := by
    apply (ae_iff_prob_eq_one ?_).mpr hb
    exact measurableSet_setOfPred.mp (hwm (measurableSet_singleton b))
  filter_upwards [heq, hfull] with x hx hxb
  simpa only [Function.comp_apply, Function.const_apply, hxb] using hx

private theorem average_memLp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f : Ω → ℂ} (hf : MemLp f 2 μ) (N : ℕ) :
    MemLp (birkhoffAverage ℂ T f N) 2 μ := by
  change MemLp ((N : ℂ)⁻¹ • (fun x => ∑ j ∈ Finset.range N, f (T^[j] x))) 2 μ
  exact (memLp_finsetSum (Finset.range N)
    (fun j _ => hf.comp_measurePreserving (hT.iterate j))).const_smul ((N : ℂ)⁻¹)

private theorem average_toLp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f : Ω → ℂ} (hf : MemLp f 2 μ) (N : ℕ) :
    (average_memLp hT hf N).toLp _ = birkhoffAverage ℂ (koopman hT) id N (hf.toLp f) := by
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  symm
  simp only [birkhoffAverage, birkhoffSum, id_eq]
  refine (Lp.coeFn_smul ((N : ℂ)⁻¹)
    (∑ j ∈ Finset.range N, (koopman hT)^[j] (hf.toLp f))).trans ?_
  let F (j : ℕ) := (koopman hT)^[j] (hf.toLp f)
  have hF (j : ℕ) : (F j : Ω → ℂ) =ᵐ[μ] f ∘ T^[j] := by
    change ((Lp.compMeasurePreserving T hT)^[j] (hf.toLp f) : Ω → ℂ) =ᵐ[μ] f ∘ T^[j]
    rw [Lp.compMeasurePreserving_iterate hT, Lp.toLp_compMeasurePreserving]
    exact MemLp.coeFn_toLp _
  have hsum := (Lp.coeFn_finsetSum (Finset.range N) F).trans
    (eventuallyEq_sum (s := Finset.range N) fun j _ => hF j)
  filter_upwards [hsum] with x hx
  simp only [Finset.sum_apply, Function.comp_apply] at hx
  change (N : ℂ)⁻¹ • (∑ j ∈ Finset.range N, F j) x =
    (N : ℂ)⁻¹ • ∑ j ∈ Finset.range N, f (T^[j] x)
  rw [hx]

set_option maxHeartbeats 500000 in
private theorem meanProjectionTendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (z : Lp ℂ 2 μ) :
    Tendsto (fun N => birkhoffAverage ℂ (koopman hT) id N z) atTop
      (𝓝 (((koopman hT).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).starProjection z)) :=
  (koopman hT).tendsto_birkhoffAverage_orthogonalProjection
    (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) T hT).norm_toContinuousLinearMap_le z

private theorem squaredSeminorm
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℂ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf)

/-- The first `j + 1` tests satisfy the geometric bound at the `j`th selected time. -/
private theorem commonSubsequence {E : ℕ → ℕ → ℝ≥0∞}
    (hE : ∀ i, Tendsto (E i) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ i, (∑' j : ℕ, E i (r (j + i))) < ∞ := by
  have h (j : ℕ) : ∃ N : ℕ, ∀ m ≥ N, ∀ i ∈ Finset.range (j + 1),
      E i m ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    apply eventually_atTop.mp
    apply (eventually_all_finset _).mpr
    intro i hi
    have hp : 0 < (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
    exact ((hE i).eventually (gt_mem_nhds hp)).mono fun _ hm => hm.le
  choose N hN using h
  let r : ℕ → ℕ := Nat.rec (N 0) fun j prev => max (prev + 1) (N (j + 1))
  have hNr : ∀ j, N j ≤ r j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  refine ⟨r, strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self _).trans_le (le_max_left _ _), fun i => ?_⟩
  have hgeom : (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) < ∞ := by rw [ENNReal.tsum_geometric_two]; simp
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun j => ?_)) hgeom
  apply (hN (j + i) _ (hNr _) i (Finset.mem_range.mpr (by omega))).trans
  rw [pow_add]
  calc
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ j * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le (by norm_num)) zero_le
    _ = _ := mul_one _

private theorem projectionConstantsErgodic
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {T : Ω → Ω} (hT : MeasurePreserving T ν ν) (z : ℕ → Lp ℂ 2 ν) (hz : DenseRange z)
    (hconst : ∀ n, ∃ c : ℂ,
      (((koopman hT).eqLocus (1 : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)).starProjection
        (z n) : Ω → ℂ) =ᵐ[ν] const Ω c) :
    Ergodic T ν := by
  let K := (koopman hT).eqLocus (1 : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
  apply (MeanProjection.ergodicIffFixedConstants hT).mpr
  intro u
  constructor
  · intro hu
    have huK : u ∈ K := hu
    have hclosed : IsClosed {x : Lp ℂ 2 ν | AEStronglyMeasurable[⊥] x ν} :=
      isClosed_aestronglyMeasurable bot_le
    have hp : AEStronglyMeasurable[⊥] (K.starProjection u) ν := by
      apply (hclosed.preimage K.starProjection.continuous).closure_subset_iff.mpr ?_ (hz u)
      rintro _ ⟨n, rfl⟩
      obtain ⟨c, hc⟩ := hconst n
      exact ⟨const Ω c, stronglyMeasurable_const, hc⟩
    rw [K.starProjection_eq_self_iff.mpr huK] at hp
    obtain ⟨w, hw, huw⟩ := hp
    let x := (nonempty_of_isProbabilityMeasure ν).some
    have hpre : MeasurableSet[⊥] (w ⁻¹' {w x}) :=
      hw.measurable (measurableSet_singleton _)
    obtain h | h := measurableSet_bot_iff.mp hpre
    · have hx : x ∈ w ⁻¹' {w x} := rfl
      rw [h] at hx
      exact hx.elim
    · refine ⟨w x, huw.mono fun y hy => hy.trans ?_⟩
      change w y ∈ ({w x} : Set ℂ)
      change y ∈ w ⁻¹' {w x}
      rw [h]
      exact mem_univ _
  · rintro ⟨c, hc⟩
    exact (MeanProjection.koopman_fixed_iff_ae hT u).mpr
      ((hT.quasiMeasurePreserving.ae_eq_comp hc).trans hc.symm)

private theorem average_measurable
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} (hT : Measurable T)
    {f : Ω → ℂ} (hf : Measurable f) (N : ℕ) :
    Measurable (birkhoffAverage ℂ T f N) := by
  unfold birkhoffAverage birkhoffSum
  change Measurable ((N : ℂ)⁻¹ • (fun x => ∑ j ∈ Finset.range N, f (T^[j] x)))
  exact (Finset.measurable_sum _ fun j _ => hf.comp (hT.iterate j)).const_smul ((N : ℂ)⁻¹)

/-- Disintegration transfers integrability of the sum of errors to almost every fibre. -/
private theorem transferSquaredErrors
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → V} (hv : AEMeasurable v μ)
    {κ : Kernel V Ω} [IsMarkovKernel κ] (hk : Disintegrates μ v id κ)
    {e : ℕ → Ω → ℝ≥0∞} (he : ∀ j, Measurable (e j))
    (hs : (∑' j, ∫⁻ x, e j x ∂μ) < ∞) :
    ∀ᵐ b ∂μ.map v, (∑' j, ∫⁻ x, e j x ∂κ b) ≠ ∞ := by
  have hmargin : (κ ∘ₘ μ.map v) = μ := by
    rw [← Measure.snd_compProd, hk, Measure.snd_map_prodMk₀ hv measurable_id.aemeasurable,
      Measure.map_id]
  have hm (j : ℕ) : Measurable (fun b => ∫⁻ x, e j x ∂κ b) := (he j).lintegral_kernel
  apply (ae_lt_top (Measurable.tsum hm) ?_).mono fun _ h => h.ne
  rw [lintegral_tsum fun j => (hm j).aemeasurable]
  convert hs.ne using 2
  funext j
  rw [← Measure.lintegral_bind κ.aemeasurable (he j).aemeasurable, hmargin]

theorem conditionalComponents : Specs.ConditionalComponents := by
  intro Ω V _ _ _ _ μ hμ T hT v κ hκ hv hk
  obtain ⟨w, hw, hvw, hvT⟩ := invariantVersion hT hv.1
  have hvm : AEMeasurable v μ :=
    (hw.mono MeanProjection.invariantField_le le_rfl).aemeasurable.congr hvw.symm
  obtain ⟨f, hf⟩ := countableTests (Ω := Ω)
  obtain ⟨hLp, hd⟩ := hf.2.1 μ
  obtain ⟨g₀, hg₀, hgen⟩ := projectedTestsGenerate μ T hT f hLp hd
  obtain ⟨G, hG, heqG⟩ :=
    (CountableFactors.measurableVersion μ (invariantField μ T) _).mp hgen.1
  let g : ℕ → Ω → ℂ := fun i x => G x i
  have hgI (i : ℕ) : Measurable[invariantField μ T] (g i) :=
    @Measurable.eval Ω ℕ (fun _ => ℂ) (invariantField μ T) _ i G hG
  have hg (i : ℕ) : Measurable (g i) := (hgI i).mono MeanProjection.invariantField_le le_rfl
  have hproj (i : ℕ) : g i =ᵐ[μ]
      ((koopman hT).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).starProjection
        ((hLp i).toLp (f i)) :=
    (heqG.symm.fun_comp (fun a => a i)).trans (hg₀ i)
  have hgLp (i : ℕ) : MemLp (g i) 2 μ := (Lp.memLp _).ae_eq (hproj i).symm
  let A (i N : ℕ) := birkhoffAverage ℂ T (f i) N
  have hAm (i N : ℕ) : Measurable (A i N) :=
    average_measurable hT.measurable (hf.1 i).1 N
  let e (i N : ℕ) (x : Ω) := ‖A i N x - g i x‖ₑ ^ 2
  have hem (i N : ℕ) : Measurable (e i N) := ((hAm i N).sub (hg i)).enorm.pow_const _
  have hE (i : ℕ) : Tendsto (fun N => ∫⁻ x, e i N x ∂μ) atTop (𝓝 0) := by
    have hlimit : (hgLp i).toLp (g i) =
        ((koopman hT).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).starProjection
          ((hLp i).toLp (f i)) := Lp.ext ((MemLp.coeFn_toLp _).trans (hproj i))
    have hL := meanProjectionTendsto hT ((hLp i).toLp (f i))
    rw [← hlimit] at hL
    have h₁ : Tendsto (fun N => eLpNorm (A i N - g i) 2 μ) atTop (𝓝 0) := by
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (A i) (average_memLp hT (hLp i)) _ (hgLp i)).mp
      convert hL using 1
      funext N
      exact average_toLp hT (hLp i) N
    have h₂ (N : ℕ) : eLpNorm (A i N - g i) 2 μ ^ 2 = ∫⁻ x, e i N x ∂μ :=
      squaredSeminorm ((hAm i N).sub (hg i)).aestronglyMeasurable
    simpa only [ENNReal.rpow_two, h₂, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      h₁.ennrpow_const 2
  obtain ⟨r, hr, hrs⟩ := commonSubsequence hE
  have hlocal : ∀ᵐ b ∂μ.map v, ∀ i : ℕ, (∑' j : ℕ, ∫⁻ x, e i (r (j + i)) x ∂κ b) ≠ ∞ :=
    ae_all_iff.mpr fun i => transferSquaredErrors hvm hk (fun j => hem i _) (hrs i)
  have hconst : ∀ᵐ b ∂μ.map v, ∀ i : ℕ, ∃ c : ℂ, g i =ᵐ[κ b] const Ω c := by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨c, _, hc⟩ := invariantObservablesConstant μ T hT v κ hv hk (g i) (hgI i).eventuallyMeasurable
    exact hc.mono fun b hb => ⟨c b, hb⟩
  filter_upwards [preservingOnComponents hT hvm hvT hk, hlocal, hconst] with b hb hs hc
  obtain ⟨hfLp, hdense⟩ := hf.2.1 (κ b)
  apply projectionConstantsErgodic hb (fun i => (hfLp i).toLp (f i)) hdense
  intro i
  obtain ⟨c, hc⟩ := hc i
  have hgl : MemLp (g i) 2 (κ b) := (memLp_const c).ae_eq hc.symm
  have ht (j : ℕ) : eLpNorm (A i (r (j + i)) - g i) 2 (κ b) ^ 2 =
      ∫⁻ x, e i (r (j + i)) x ∂κ b :=
    squaredSeminorm ((hAm i _).sub (hg i)).aestronglyMeasurable
  have ht₀ := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hs i)
  have ht₁ : Tendsto (fun j => eLpNorm (A i (r (j + i)) - g i) 2 (κ b)) atTop (𝓝 0) := by
    have ht₂ := ht₀.ennrpow_const (1 / 2)
    simp only [← ht, ← ENNReal.rpow_two, ← ENNReal.rpow_mul] at ht₂
    norm_num at ht₂
    exact ht₂
  have hlocalLimit : Tendsto (fun j => birkhoffAverage ℂ (koopman hb) id (r (j + i))
      ((hfLp i).toLp (f i))) atTop (𝓝 (hgl.toLp (g i))) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => A i (r (j + i)))
      (fun j => average_memLp hb (hfLp i) _) _ hgl).mpr ht₁
    convert h using 1
    funext j
    exact (average_toLp hb (hfLp i) (r (j + i))).symm
  have hotherLimit := (meanProjectionTendsto hb ((hfLp i).toLp (f i))).comp
    (hr.tendsto_atTop.comp (tendsto_add_atTop_nat i))
  rw [tendsto_nhds_unique hotherLimit hlocalLimit]
  exact ⟨c, (MemLp.coeFn_toLp _).trans hc⟩

theorem decompositionGiven : Specs.DecompositionGiven := by
  intro Ω V _ _ _ _ μ hμ T hT v hg
  obtain ⟨w, hw, hvw, _⟩ := invariantVersion hT hg.1
  have hv : AEMeasurable v μ :=
    (hw.mono MeanProjection.invariantField_le le_rfl).aemeasurable.congr hvw.symm
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let κ := condDistrib id v μ
  have hκ : Disintegrates μ v id κ :=
    compProd_map_condDistrib hv measurable_id.aemeasurable
  exact ⟨κ, inferInstance, hκ, conditionalComponents μ T hT v κ hg hκ⟩

theorem existsDecomposition : Specs.ExistsDecomposition := by
  intro Ω _ _ μ hμ T hT
  obtain ⟨f, hf⟩ := countableTests (Ω := Ω)
  obtain ⟨hfLp, hd⟩ := hf.2.1 μ
  obtain ⟨g, _, hg⟩ := projectedTestsGenerate μ T hT f hfLp hd
  let v : Ω → ℕ → ℂ := fun x n => g n x
  obtain ⟨κ, hκ, hdis, herg⟩ := decompositionGiven μ T hT v hg
  exact ⟨v, κ, hκ, hg, hdis, herg⟩

end ComplexShiftLimits.ErgodicComponents
