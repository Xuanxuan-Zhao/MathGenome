import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Realize
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RealizationInput
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SamplerApprox
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ModelSampling
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.TightNormed

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BoundedContinuousFunction
open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform)

namespace ArithmeticShiftLaws

noncomputable section

open RealizationInputSpec (Input clip)
open ShiftLawSpec (Path)
open ShiftLimits.ProcessSpec (iid)
open RealizeSpec

set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

local instance : SecondCountableTopology Circle :=
  inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))

open private circlePolish from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths
open private clip_of_mem continuous_clip from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RealizationInput
open private position_mem_interval measurable_siteInput continuous_clipInput from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SamplerApprox
open private uniform_probability from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration

private abbrev Output (r : ℕ) := Fin r → ℂ

private def dyadic (l : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ l

private theorem dyadic_pos (l : ℕ) : 0 < dyadic l := by unfold dyadic; positivity

private theorem dyadic_limit : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private def cappedDist {E : Type*} [NormedAddCommGroup E] (a b : E) : ℝ :=
  min 1 ‖a - b‖

private theorem capped_nonneg {E : Type*} [NormedAddCommGroup E] (a b : E) :
    0 ≤ cappedDist a b := le_min zero_le_one (norm_nonneg _)

private theorem capped_le_one {E : Type*} [NormedAddCommGroup E] (a b : E) :
    cappedDist a b ≤ 1 := min_le_left _ _

private theorem capped_triangle {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    cappedDist a c ≤ cappedDist a b + cappedDist b c := by
  by_cases hab : ‖a - b‖ ≤ 1
  · by_cases hbc : ‖b - c‖ ≤ 1
    · simpa only [cappedDist, min_eq_right hab, min_eq_right hbc] using
        (min_le_right (1 : ℝ) ‖a - c‖).trans (norm_sub_le_norm_sub_add_norm_sub a b c)
    · have hbc' : cappedDist b c = 1 := min_eq_left (le_of_not_ge hbc)
      exact (capped_le_one _ _).trans (by linarith [capped_nonneg a b])
  · calc
      cappedDist a c ≤ 1 := capped_le_one _ _
      _ ≤ cappedDist a b + cappedDist b c := by
        have hab' : cappedDist a b = 1 := min_eq_left (le_of_not_ge hab)
        rw [hab']
        linarith [capped_nonneg b c]

private theorem capped_symm {E : Type*} [NormedAddCommGroup E] (a b : E) :
    cappedDist a b = cappedDist b a := by simp [cappedDist, norm_sub_rev]

private theorem integrable_capped {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f g : Ω → E} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => cappedDist (f x) (g x)) P := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_const.min (hf.sub hg).norm).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (capped_nonneg _ _)]
    exact capped_le_one _ _

private theorem ae_capped_convergence {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : ℕ → Ω → E) (g : Ω → E) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (herr : ∀ l, (∫ x, cappedDist (f l x) (g x) ∂P) ≤ dyadic l) :
    ∀ᵐ x ∂P, Tendsto (fun l => f l x) atTop (𝓝 (g x)) := by
  let F (l : ℕ) (x : Ω) := ENNReal.ofReal (cappedDist (f l x) (g x))
  have hm (l : ℕ) : AEMeasurable (F l) P :=
    (measurable_const.min ((hf l).sub hg).norm).ennreal_ofReal.aemeasurable
  have hsum : (∫⁻ x, ∑' l, F l x ∂P) ≠ ∞ := by
    rw [lintegral_tsum hm]
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal 2) ENNReal.ofReal_ne_top
    calc
      _ ≤ ∑' l, ENNReal.ofReal (dyadic l) := by
        apply ENNReal.tsum_le_tsum
        intro l
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_capped (hf l) hg) (ae_of_all _ fun x => capped_nonneg (f l x) (g x))]
        exact ENNReal.ofReal_le_ofReal (herr l)
      _ = ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => (dyadic_pos l).le),
          show (∑' l, dyadic l) = 2 from tsum_geometric_inv_two]
        exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hsum] with x hx
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  filter_upwards [ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with l hl
  have hlt : cappedDist (f l x) (g x) < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).1 hl
  rw [dist_eq_norm]
  rcases min_lt_iff.mp hlt with h | h
  · exact (not_lt_of_ge (min_le_left _ _) h).elim
  · exact h.trans_le (min_le_right _ _)

private theorem map_tendsto_of_ae {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [TopologicalSpace A] [OpensMeasurableSpace A]
    (P : ProbabilityMeasure Ω) {f : ℕ → Ω → A} {g : Ω → A}
    (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (h : ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun l => f l x) atTop (𝓝 (g x))) :
    Tendsto (fun l => P.map (f l)) atTop (𝓝 (P.map g)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro ψ
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map hg.aemeasurable ψ.continuous.measurable.aestronglyMeasurable]
  have he (l : ℕ) := integral_map (μ := (P : Measure Ω)) (hf l).aemeasurable
    ψ.continuous.measurable.aestronglyMeasurable
  simp_rw [he]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖ψ‖)
    (fun l => (ψ.continuous.measurable.comp (hf l)).aestronglyMeasurable)
    (integrable_const _)
    (fun l => ae_of_all _ fun x => ψ.norm_coe_le_norm _) (h.mono fun x hx =>
      ψ.continuous.continuousAt.tendsto.comp hx)

private def sampledInput {I : Type} (x : BackgroundSpec.Point I × Path UniformDomain) :
    Path (Input I) :=
  fun h => SamplerApproxSpec.compactInput h (x.1, x.2 h)

private theorem measurable_sampledInput {I : Type} [Countable I] :
    Measurable (sampledInput (I := I)) := by
  apply Measurable.of_eval
  intro h
  exact continuous_clipInput.measurable.comp ((measurable_siteInput h).comp
    (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd)))

private theorem uniform_to_real : uniform.map (Subtype.val : UniformDomain → ℝ) =
    (UniformBitsSpec.uniformLetter : Measure ℝ) := by
  rw [OrdinaryV89.ApDisintegration.Specs.uniform,
    map_comap_subtype_coe measurableSet_Ico]
  rfl

private theorem sampledInput_law {I : Type} [Countable I] (μ : BackgroundSpec.Law I) :
    (((μ : Measure (BackgroundSpec.Point I)).prod
      (Measure.infinitePi fun _ : ℤ => uniform)).map (sampledInput (I := I))) =
      (realizationInputLaw μ : Measure (Path (Input I))) := by
  let : IsProbabilityMeasure uniform := uniform_probability
  let noise := Measure.infinitePi fun _ : ℤ => uniform
  let E := BackgroundSpec.expandBackground (I := I)
  let val : Path UniformDomain → Path ℝ := fun x h => (x h : ℝ)
  have hv : Measurable val := Measurable.of_eval fun h =>
    measurable_subtype_coe.comp (measurable_pi_apply h)
  have hn : noise.map val = (iid UniformBitsSpec.uniformLetter : Measure _) := by
    rw [show noise.map val = Measure.infinitePi (fun _ : ℤ =>
      uniform.map (Subtype.val : UniformDomain → ℝ)) from
        Measure.infinitePi_map_pi _ (fun _ => measurable_subtype_coe)]
    simp only [uniform_to_real]
    rfl
  let pack : Path (BackgroundSpec.Site I) × Path ℝ → Path (Input I) :=
    fun x h => ((x.1 h).1, clip (x.1 h).2.1, (x.1 h).2.2, clip (x.2 h))
  have hp : Measurable pack := Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp measurable_fst).fst.prodMk
      ((continuous_clip.measurable.comp ((measurable_pi_apply h).comp measurable_fst).snd.fst).prodMk
        (((measurable_pi_apply h).comp measurable_fst).snd.snd.prodMk
          (continuous_clip.measurable.comp ((measurable_pi_apply h).comp measurable_snd))))
  change Measure.map sampledInput ((μ : Measure _).prod noise) =
    Measure.map pack ((Measure.map E (μ : Measure _)).prod (iid UniformBitsSpec.uniformLetter : Measure _))
  rw [← hn, Measure.map_prod_map _ _ measurableExpandBackground hv,
    Measure.map_map hp (measurableExpandBackground.prodMap hv)]
  apply Measure.map_congr
  exact ae_of_all _ fun x => funext fun h => by
    change SamplerApproxSpec.compactInput h (x.1, x.2 h) = pack (E x.1, val x.2) h
    have hclip (y : ℝ) : projIcc 0 1 zero_le_one y = clip y := rfl
    simp only [SamplerApproxSpec.compactInput, hclip, pack, E, val,
      clip_of_mem ⟨(x.2 h).property.1, (x.2 h).property.2.le⟩]

private def recoverBackground {I : Type} (x : Path (Input I)) : BackgroundSpec.Point I :=
  ((x 0).1, ((x 0).2.1 : ℝ), fun h => (x h).2.2.1)

private theorem continuous_recoverBackground {I : Type} :
    Continuous (recoverBackground (I := I)) :=
  (continuous_apply 0).fst.prodMk
    ((continuous_subtype_val.comp (continuous_apply 0).snd.fst).prodMk
      (continuous_pi fun h => (continuous_apply h).snd.snd.fst))

/-- The tag records positive arguments, so decoding can use the same fixed
default at every nonpositive argument. -/
private def tagPath {I : Type} (x : Path (Input I)) : Path (Bool × Input I) :=
  fun h => (true, x h)

private def decodeApprox {I : Type} {r : ℕ} (d : Output r) (A : Input I →ᵇ Output r)
    (x : Path (Bool × Input I)) : BackgroundSpec.Point I × Path (Output r) :=
  (recoverBackground (fun h => (x h).2), fun h => if (x h).1 then A (x h).2 else d)

private theorem continuous_decodeApprox {I : Type} {r : ℕ} (d : Output r)
    (A : Input I →ᵇ Output r) : Continuous (decodeApprox d A) := by
  refine (continuous_recoverBackground.comp (continuous_pi fun h => (continuous_apply h).snd)).prodMk
    (continuous_pi fun h => ?_)
  apply Continuous.if (p := fun x : Path (Bool × Input I) => (x h).1 = true)
  · intro x hx
    have hf : Continuous (fun x : Path (Bool × Input I) => (x h).1) :=
      continuous_fst.comp (continuous_apply h)
    have hc := (isClopen_discrete ({true} : Set Bool)).preimage hf
    change x ∈ frontier ((fun x : Path (Bool × Input I) => (x h).1) ⁻¹' {true}) at hx
    rw [hc.frontier_eq] at hx
    exact hx.elim
  · exact A.continuous.comp (continuous_apply h).snd
  · exact continuous_const

private theorem prefix_ae_mem (N : ℕ+) :
    ∀ᵐ n ∂(ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ), n ∈ Icc 1 (N : ℕ) := by
  apply (mem_ae_iff_prob_eq_one (measurableSet_Icc (α := ℕ))).2
  exact uniformOn_self (finite_Icc _ _) ⟨1, le_rfl, N.property⟩

private theorem decode_empirical {I : Type} [Countable I] {r : ℕ}
    (N : ℕ+) (J : ℕ) (t : I → ℝ) (d : Output r) (A : Input I →ᵇ Output r) :
    let inputDefault : Input I := (0, clip 0, 1, clip 0)
    let Y := realizationInput N J t
    let X := A ∘ Y
    (ShiftLawSpec.ordinaryEmpiricalLaw (false, inputDefault) (fun n => (true, Y n)) N).map
      (decodeApprox d A) =
      realizationEmpiricalLaw N t d X := by
  intro inputDefault Y X
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ShiftLawSpec.ordinaryEmpiricalLaw, ShiftLimits.ProcessSpec.empiricalLaw,
    realizationEmpiricalLaw, ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_decodeApprox d A).measurable (measurable_of_countable _),
    Measure.map_map (by fun_prop) (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [prefix_ae_mem N] with n hn
  have hn' : 0 < n := hn.1
  have hpos : (n : ℝ) / (N : ℕ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by exact_mod_cast N.pos)).2 (by exact_mod_cast hn.2)⟩
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (funext fun h => ?_))) (funext fun h => ?_)
  · simp [decodeApprox, recoverBackground, ShiftLimits.ProcessSpec.shiftedRow,
      CoreSpec.signedExtension, hn', Y, realizationInput, RealizationInputSpec.realizationInput]
  · simp [decodeApprox, recoverBackground, ShiftLimits.ProcessSpec.shiftedRow,
      CoreSpec.signedExtension, hn', Y, realizationInput, RealizationInputSpec.realizationInput,
      clip_of_mem hpos]
  · funext i
    change (CoreSpec.signedExtension (false, inputDefault) (fun m => (true, Y m))
      ((n : ℤ) + h)).2.2.2.1 i =
      BackgroundSpec.frequencyPhase (t i) ((n : ℤ) + h)
    by_cases hnh : 0 < (n : ℤ) + h
    · have hcast : (((n : ℤ) + h).toNat : ℝ) = (n : ℝ) + (h : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnh.le
      simp [CoreSpec.signedExtension, BackgroundSpec.frequencyPhase, hnh, Y, realizationInput,
        RealizationInputSpec.realizationInput, hcast]
    · simp [CoreSpec.signedExtension, BackgroundSpec.frequencyPhase, hnh, inputDefault]
  · change (decodeApprox d A (fun k =>
      CoreSpec.signedExtension (false, inputDefault) (fun m => (true, Y m)) ((n : ℤ) + k))).2 h =
        CoreSpec.signedExtension d X ((n : ℤ) + h)
    by_cases hnh : 0 < (n : ℤ) + h <;> simp [decodeApprox, CoreSpec.signedExtension, hnh, X]

private theorem choose_cutoffs {L : Type*} [PseudoMetricSpace L]
    (ν : ℕ → ℕ → L) (νlim : ℕ → L) (target : L)
    (hν : ∀ l, Tendsto (ν l) atTop (𝓝 (νlim l)))
    (hlim : Tendsto νlim atTop (𝓝 target))
    (good : ℕ → ℕ → Prop) (hgood : ∀ l, ∀ᶠ n in atTop, good l n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ l, good l (φ l)) ∧
      Tendsto (fun l => ν l (φ l)) atTop (𝓝 target) := by
  have ht (l : ℕ) : ∃ k : ℕ, ∀ n ≥ k, good l n ∧ dist (ν l n) (νlim l) < dyadic l := by
    apply eventually_atTop.1
    exact (hgood l).and (Metric.tendsto_nhds.1 (hν l) _ (dyadic_pos l))
  choose k hk using ht
  let φ : ℕ → ℕ := fun l => Nat.rec (k 0) (fun i prev => max (k (i + 1)) (prev + 1)) l
  have hφ (l : ℕ) : k l ≤ φ l := by
    cases l with
    | zero => exact le_rfl
    | succ i => exact le_max_left _ _
  refine ⟨φ, strictMono_nat_of_lt_succ (fun l =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), fun l => (hk l _ (hφ l)).1, ?_⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε),
    dyadic_limit.eventually (gt_mem_nhds (half_pos hε))] with l h₁ h₂
  have h₃ := (hk l _ (hφ l)).2
  have h₄ := dist_triangle (ν l (φ l)) (νlim l) target
  linarith

private theorem row_marginal {E : Type*} [MeasurableSpace E] (N : ℕ+)
    (d : E) (X : ℕ → E) :
    (ShiftLawSpec.ordinaryEmpiricalLaw d X N).map (fun x => x 0) = (ShiftLimits.ProcessSpec.uniformPrefix N).map X := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ShiftLawSpec.ordinaryEmpiricalLaw, ShiftLimits.ProcessSpec.empiricalLaw,
    ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply 0) (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [prefix_ae_mem N] with n hn
  have hn' : 0 < n := hn.1
  simp [ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hn']

private theorem ordinary_marginal {I : Type} {r : ℕ} (N : ℕ+) (t : I → ℝ)
    (d : Output r) (X : ℕ → Output r) :
    ModelSpec.observationLaw (realizationEmpiricalLaw N t d X) =
      ShiftLawSpec.ordinaryEmpiricalLaw d X N := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ModelSpec.observationLaw, realizationEmpiricalLaw, ShiftLawSpec.ordinaryEmpiricalLaw,
    ShiftLimits.ProcessSpec.empiricalLaw, ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd (by fun_prop),
    Measure.map_map (by fun_prop) (measurable_of_countable _)]
  rfl

private theorem tight_of_row_limit {r : ℕ} (N : ℕ → ℕ+) (X : ℕ → ℕ → Output r)
    (hN : CoreSpec.IsCutoffSequence (fun l => (N l : ℕ))) (d : Output r)
    (ρ : ShiftLawSpec.ProcessLaw (Output r))
    (h : Tendsto (fun l => ShiftLawSpec.ordinaryEmpiricalLaw d (X l) (N l))
      atTop (𝓝 ρ)) :
    PhaseClassSpec.IsTight (fun l => (N l : ℕ)) hN X := by
  let laws : ℕ → ProbabilityMeasure (Output r) := fun l => (ShiftLimits.ProcessSpec.uniformPrefix (N l)).map (X l)
  have hlim : Tendsto laws atTop (𝓝 (ρ.map (fun x => x 0))) := by
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_apply 0)
    simpa only [row_marginal] using hmap
  have ht : IsTightMeasureSet { (p : ProbabilityMeasure (Output r)).toMeasure | p ∈ Set.range laws } := by
    apply isTightMeasureSet_of_isCompact_closure
    exact hlim.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hlim.isCompact_insert_range.isClosed)
  intro ε hε
  obtain ⟨K, hK⟩ := ((tendsto_measure_norm_gt_of_isTightMeasureSet ht).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))).exists
  refine ⟨K, fun l => ?_⟩
  have hmem : (laws l).toMeasure ∈
      { (p : ProbabilityMeasure (Output r)).toMeasure | p ∈ Set.range laws } :=
    ⟨laws l, ⟨l, rfl⟩, rfl⟩
  have hKl : (laws l).toMeasure {x | K < ‖x‖} ≤ ENNReal.ofReal (ε / 2) :=
    (le_iSup₂ (f := fun m (_ : m ∈ _) => m {x | K < ‖x‖}) (laws l).toMeasure hmem).trans hK.le
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _)
    (measurableSet_lt measurable_const measurable_norm)] at hKl
  exact hKl.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith))

private theorem capped_mean_limsup_iff {r : ℕ} (N : ℕ → ℕ+)
    (X Y : ℕ → ℕ → Output r) (b : ℝ) :
    let err := fun l => ∫ n, cappedDist (X l n) (Y l n)
      ∂(ShiftLimits.ProcessSpec.uniformPrefix (N l) : Measure ℕ)
    limsup err atTop ≤ b ↔ ∀ c > b, ∀ᶠ l in atTop, err l < c := by
  intro err
  have hlo (l : ℕ) : 0 ≤ err l := integral_nonneg fun _ => capped_nonneg _ _
  have hhi (l : ℕ) : err l ≤ 1 := by
    calc
      _ ≤ ∫ _ : ℕ, (1 : ℝ) ∂(ShiftLimits.ProcessSpec.uniformPrefix (N l) : Measure ℕ) :=
        integral_mono (integrable_capped (measurable_of_countable _) (measurable_of_countable _))
          (integrable_const _) (fun n => capped_le_one (X l n) (Y l n))
      _ = 1 := by simp
  exact limsup_le_iff (IsCoboundedUnder.of_frequently_ge (Eventually.of_forall hlo).frequently)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall hhi))

private theorem bounded_test_transfer {r : ℕ} (N : ℕ → ℕ+)
    (hN : CoreSpec.IsCutoffSequence (fun l => (N l : ℕ)))
    (X : ℕ → ℕ → Output r) (Xapprox : ℕ → ℕ → ℕ → Output r)
    (htight : PhaseClassSpec.IsTight (fun l => (N l : ℕ)) hN X)
    (hPA : ∀ j (ψ : Output r →ᵇ ℂ), PhaseClassSpec.IsPhaseApproximable
      (fun l => (N l : ℕ)) (fun l n => ψ (Xapprox j l n)))
    (herr : ∀ j, limsup (fun l => ∫ n, cappedDist (X l n) (Xapprox j l n)
      ∂(ShiftLimits.ProcessSpec.uniformPrefix (N l) : Measure ℕ)) atTop ≤ dyadic j) :
    PhaseClassSpec.PhaseApproximationTests (fun l => (N l : ℕ)) X := by
  intro ψ
  apply phaseApproximable_of_meanApprox _ hN
  · exact ⟨‖ψ‖, fun _ _ _ => ψ.norm_coe_le_norm _⟩
  intro ε hε
  let B := 2 * ‖ψ‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound (a b : Output r) : ‖ψ a - ψ b‖ ≤ B := by
    have hn := norm_sub_le (ψ a) (ψ b)
    have ha := ψ.norm_coe_le_norm a
    have hb := ψ.norm_coe_le_norm b
    dsimp [B]
    linarith
  obtain ⟨K, hK⟩ := htight (ε / (4 * B)) (by positivity)
  let C := Metric.closedBall (0 : Output r) (K + 1)
  have hu := (isCompact_closedBall (0 : Output r) (K + 1)).uniformContinuousOn_of_continuous
    ψ.continuous.continuousOn
  obtain ⟨δ₀, hδ₀, hosc⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 4) (by positivity)
  let δ := min 1 δ₀
  have hδ : 0 < δ := lt_min zero_lt_one hδ₀
  let γ := ε * δ / (4 * B)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨j, hj⟩ := (dyadic_limit.eventually (gt_mem_nhds hγ)).exists
  refine ⟨fun l n => ψ (Xapprox j l n), hPA j ψ, ?_⟩
  apply lt_of_le_of_lt (b := 3 * ε / 4) (limsup_le_of_le ?_ ?_) (by linarith)
  · apply IsCoboundedUnder.of_frequently_ge (a := 0)
    exact (Eventually.of_forall fun l => by
      exact (integral_nonneg fun _ => norm_nonneg _).trans_eq
        (prefixAverage_eq_integral (N l : ℕ) (N l).pos
          (fun n => ‖ψ (X l n) - ψ (Xapprox j l n)‖)).symm).frequently
  filter_upwards [(capped_mean_limsup_iff N X (Xapprox j) (dyadic j)).1 (herr j) γ hj] with l hl
  let P : Measure ℕ := ShiftLimits.ProcessSpec.uniformPrefix (N l)
  let T : Set ℕ := {n | K < ‖X l n‖}
  let e (n : ℕ) := cappedDist (X l n) (Xapprox j l n)
  let tail (n : ℕ) := T.indicator (fun _ => B) n
  have pointwise (n : ℕ) :
      ‖ψ (X l n) - ψ (Xapprox j l n)‖ ≤ ε / 4 + (B / δ) * e n + tail n := by
    have he : 0 ≤ (B / δ) * e n := mul_nonneg (by positivity) (capped_nonneg _ _)
    by_cases hn : n ∈ T
    · dsimp [tail]
      rw [indicator_of_mem hn]
      linarith [hbound (X l n) (Xapprox j l n)]
    dsimp [tail]
    rw [indicator_of_notMem hn, add_zero]
    by_cases he' : δ ≤ e n
    · have hbe : B ≤ (B / δ) * e n := by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; gcongr
      linarith [hbound (X l n) (Xapprox j l n)]
    have hn' : ‖X l n‖ ≤ K := le_of_not_gt hn
    have hclose : dist (X l n) (Xapprox j l n) < δ := by
      rw [dist_eq_norm]
      rcases min_lt_iff.mp (lt_of_not_ge he') with h | h
      · exact (not_lt_of_ge (min_le_left _ _) h).elim
      · exact h
    have hnorm : ‖Xapprox j l n‖ ≤ ‖X l n‖ + dist (X l n) (Xapprox j l n) := by
      rw [dist_eq_norm, norm_sub_rev]
      have h := norm_add_le (Xapprox j l n - X l n) (X l n)
      rw [sub_add_cancel] at h
      linarith only [h]
    have ha : X l n ∈ C := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hb : Xapprox j l n ∈ C := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hclose.trans_le (min_le_left 1 δ₀)]
    have ho := hosc _ ha _ hb (hclose.trans_le (min_le_right 1 δ₀))
    rw [dist_eq_norm] at ho
    linarith
  have hi : Integrable e P :=
    integrable_capped (measurable_of_countable _) (measurable_of_countable _)
  have hti : Integrable tail P := (integrable_const _).indicator ((Set.to_countable T).measurableSet)
  have hψ : Integrable (fun n => ‖ψ (X l n) - ψ (Xapprox j l n)‖) P :=
    (integrable_const B).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun n => by simpa using hbound (X l n) (Xapprox j l n))
  have htail : (∫ n, tail n ∂P) ≤ ε / 4 := by
    dsimp only [tail]
    rw [integral_indicator ((Set.to_countable T).measurableSet), setIntegral_const, smul_eq_mul]
    have hreal : P.real T ≤ ε / (4 * B) := by
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hK l).le)
    calc
      P.real T * B ≤ (ε / (4 * B)) * B := mul_le_mul_of_nonneg_right hreal hB.le
      _ = ε / 4 := by field_simp
  have hemean : (B / δ) * (∫ n, e n ∂P) ≤ ε / 4 := by
    calc
      _ ≤ (B / δ) * γ := mul_le_mul_of_nonneg_left hl.le (by positivity)
      _ = ε / 4 := by dsimp [γ]; field_simp
  refine (prefixAverage_eq_integral (N l : ℕ) (N l).pos
      (fun n => ‖ψ (X l n) - ψ (Xapprox j l n)‖)).trans_le ?_
  calc
    _ ≤ ∫ n, ε / 4 + (B / δ) * e n + tail n ∂P :=
      integral_mono hψ (((integrable_const _).add (hi.const_mul _)).add hti) pointwise
    _ ≤ 3 * ε / 4 := by
      calc
        _ = (∫ n, ε / 4 + (B / δ) * e n ∂P) + ∫ n, tail n ∂P :=
          integral_add ((integrable_const _).add (hi.const_mul _)) hti
        _ = ((∫ _ : ℕ, ε / 4 ∂P) + (∫ n, (B / δ) * e n ∂P)) + ∫ n, tail n ∂P := by
          congr 1
          exact integral_add (integrable_const _) (hi.const_mul _)
        _ ≤ 3 * ε / 4 := by
          rw [integral_const, integral_const_mul, probReal_univ, one_smul]
          linarith

open private empirical_letterMap from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UniformBits

private theorem tagged_input_limit {I : Type} [Countable I] (N : ℕ → ℕ+)
    (J : ℕ → ℕ) (t : ℕ → I → ℝ) (μ : BackgroundSpec.Law I)
    (a : Input I) (hμ : BackgroundSpec.IsBackgroundLimitAlong N t μ) (hJ : Tendsto J atTop atTop) :
    Tendsto (fun l => ShiftLawSpec.ordinaryEmpiricalLaw (false, a)
        (fun n => (true, realizationInput (N l) (J l) (t l) n)) (N l))
      atTop (𝓝 ((realizationInputLaw μ).map tagPath)) := by
  let : PolishSpace Circle := circlePolish
  let : PolishSpace RealizationInputSpec.UnitInterval := isClosed_Icc.polishSpace
  let Y := fun l => realizationInput (N l) (J l) (t l)
  have h := realizationInputLimit N J t μ a hμ hJ
  have hc : Continuous (tagPath (I := I)) :=
    continuous_pi fun k => continuous_const.prodMk (continuous_apply k)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 hc
  have he (l : ℕ) := empirical_letterMap (fun x : Input I => (true, x))
    (measurable_const.prodMk measurable_id) a (Y l) (N l)
  have ht' : Tendsto (fun l => ShiftLawSpec.ordinaryEmpiricalLaw (true, a)
      (fun n => (true, Y l n)) (N l)) atTop (𝓝 ((realizationInputLaw μ).map tagPath)) :=
    ht.congr fun l => he l
  exact ((ComplexShiftLimits.ShiftLaws.nonpositiveConvention
    (fun l => CoreSpec.signedExtension (true, a) (fun n => (true, Y l n)))
    (fun l => CoreSpec.signedExtension (false, a) (fun n => (true, Y l n)))
    N ((realizationInputLaw μ).map tagPath) (by intro l k hk; simp [CoreSpec.signedExtension, hk])).1
      ⟨h.1, ht'⟩).2

private theorem sampled_site_law {I : Type} (μ : BackgroundSpec.Law I) (h : ℤ) :
    let P := (μ : Measure (BackgroundSpec.Point I)).prod (Measure.infinitePi fun _ : ℤ => uniform)
    P.map (fun x : BackgroundSpec.Point I × Path UniformDomain => (x.1, x.2 h)) =
      (μ : Measure (BackgroundSpec.Point I)).prod uniform := by
  let : IsProbabilityMeasure uniform := uniform_probability
  dsimp only
  rw [show (fun x : BackgroundSpec.Point I × Path UniformDomain => (x.1, x.2 h)) =
    Prod.map id (fun x => x h) from rfl, ← Measure.map_prod_map _ _ measurable_id
      (measurable_pi_apply h), Measure.map_id, Measure.infinitePi_map_eval]

/-- The converse in Theorem D, along the original background cutoffs after
extraction. Selection uses weak convergence of the full mapped path laws. -/
theorem deterministicRealization : RealizeSpec.deterministicRealizationStatement := by
  classical
  intro I _ r N t μ κ joint d hμ hmodel
  let : PolishSpace Circle := circlePolish
  let : IsProbabilityMeasure uniform := uniform_probability
  obtain ⟨D, joint', hD, _, hjoint', hmodel'⟩ :=
    ModelSampling.realization μ κ hmodel.1 hmodel.2.1
  have hjoint : joint' = joint := ModelSampling.uniqueness μ κ _ _ hmodel' hmodel
  obtain ⟨A, _, herr⟩ := samplerApproximation r μ hmodel.1 D hD
  let P : ProbabilityMeasure (BackgroundSpec.Point I × Path UniformDomain) :=
    ⟨(μ : Measure _).prod (Measure.infinitePi fun _ : ℤ => uniform), inferInstance⟩
  let site (h : ℤ) (x : BackgroundSpec.Point I × UniformDomain) :=
    (BackgroundSpec.expandBackground x.1 h, x.2)
  let M (l : ℕ) := decodeApprox d (A l)
  let G (x : BackgroundSpec.Point I × Path UniformDomain) :
      BackgroundSpec.Point I × Path (Output r) :=
    (x.1, fun h => D (site h (x.1, x.2 h)))
  have hG : Measurable G :=
    measurable_fst.prodMk (Measurable.of_eval fun h =>
      hD.comp ((measurable_siteInput h).comp
        (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))))
  have ha (l : ℕ) : Measurable (M l ∘ tagPath ∘ sampledInput) :=
    (continuous_decodeApprox d (A l)).measurable.comp
      ((Measurable.of_eval fun h => measurable_const.prodMk (measurable_pi_apply h)).comp
        measurable_sampledInput)
  -- The dyadic mean errors are summable at each site. Countably many sites
  -- therefore converge together almost surely under the sampling coupling.
  have hcoord (h : ℤ) : ∀ᵐ x ∂P.toMeasure,
      Tendsto (fun l => A l (sampledInput x h)) atTop (𝓝 (D (site h (x.1, x.2 h)))) := by
    let f (l : ℕ) (x : BackgroundSpec.Point I × UniformDomain) :=
      A l (SamplerApproxSpec.compactInput h x)
    have hf (l : ℕ) : Measurable (f l) :=
      (A l).continuous.measurable.comp
        (continuous_clipInput.measurable.comp (measurable_siteInput h))
    have hconv := ae_capped_convergence (P := (μ : Measure _).prod uniform) f (D ∘ site h)
      hf (hD.comp (measurable_siteInput h)) (fun l => (herr l h).le)
    let ev (x : BackgroundSpec.Point I × Path UniformDomain) := (x.1, x.2 h)
    have hev : MeasurePreserving ev P.toMeasure ((μ : Measure _).prod uniform) :=
      ⟨measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd), sampled_site_law μ h⟩
    exact hev.quasiMeasurePreserving.ae hconv
  have hrec : ∀ᵐ x ∂P.toMeasure, recoverBackground (sampledInput x) = x.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (position_mem_interval μ hmodel.1)]
      with x hp
    have hz : ResidueSpecs.translateValue 0 x.1.1 = x.1.1 := by
      simp [ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]
    have hclip : projIcc 0 1 zero_le_one x.1.2.1 = ⟨x.1.2.1, hp⟩ := projIcc_of_mem _ hp
    simp [recoverBackground, sampledInput, SamplerApproxSpec.compactInput,
      BackgroundSpec.expandBackground, hz, hclip]
  have hconv : ∀ᵐ x ∂P.toMeasure,
      Tendsto (fun l => (M l ∘ tagPath ∘ sampledInput) x) atTop (𝓝 (G x)) := by
    filter_upwards [hrec, ae_all_iff.2 hcoord] with x hx hc
    exact (tendsto_const_nhds (x := x.1)).congr (fun _ => hx.symm) |>.prodMk_nhds
      (tendsto_pi_nhds.2 hc)
  have hmap := map_tendsto_of_ae P ha hG hconv
  have htag : Measurable (tagPath (I := I)) :=
    Measurable.of_eval fun h => measurable_const.prodMk (measurable_pi_apply h)
  have hlim (l : ℕ) :
      P.map (M l ∘ tagPath ∘ sampledInput) = ((realizationInputLaw μ).map tagPath).map (M l) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_decodeApprox d (A l)).measurable htag,
      ← sampledInput_law μ, Measure.map_map ((continuous_decodeApprox d (A l)).measurable.comp htag)
        measurable_sampledInput]
    rfl
  have hPG : P.map G = joint := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [← hjoint, ProbabilityMeasure.toMeasure_map, hjoint']
    rfl
  simp_rw [hlim, hPG] at hmap
  let Y (l : ℕ) := realizationInput (N l) l (t l)
  let a : Input I := (0, clip 0, 1, clip 0)
  let inputLaws (l : ℕ) := ShiftLawSpec.ordinaryEmpiricalLaw a (Y l) (N l)
  let inputLimit := realizationInputLaw μ
  have hinput : Tendsto inputLaws atTop (𝓝 inputLimit) := (realizationInputLimit N id t μ a hμ tendsto_id).2
  have htagged := tagged_input_limit N id t μ a hμ tendsto_id
  let ν (l k : ℕ) := realizationEmpiricalLaw (N k) (t k) d (A l ∘ Y k)
  have hν (l : ℕ) : Tendsto (ν l) atTop (𝓝 ((inputLimit.map tagPath).map (M l))) := by
    have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htagged
      (continuous_decodeApprox d (A l))
    exact hpush.congr (fun k => decode_empirical (N k) k (t k) d (A l))
  let test (i j : ℕ) (x : Path (Input I)) := cappedDist (A i (x 0)) (A j (x 0))
  have htest (i j : ℕ) : Continuous (test i j) :=
    continuous_const.min (((A i).continuous.comp (continuous_apply 0)).sub
      ((A j).continuous.comp (continuous_apply 0))).norm
  let bcf (i j : ℕ) : Path (Input I) →ᵇ ℝ :=
    ⟨⟨test i j, htest i j⟩, ⟨1, fun x y => by
      rw [Real.dist_eq, abs_le]
      constructor <;> dsimp [test] <;>
        linarith [capped_nonneg (A i (x 0)) (A j (x 0)), capped_nonneg (A i (y 0)) (A j (y 0)),
          capped_le_one (A i (x 0)) (A j (x 0)), capped_le_one (A i (y 0)) (A j (y 0))]⟩⟩
  let pairMean (i j k : ℕ) := ∫ x, test i j x ∂(inputLaws k : Measure _)
  let pairLimit (i j : ℕ) := ∫ x, test i j x ∂(inputLimit : Measure _)
  have hpair (i j : ℕ) : Tendsto (pairMean i j) atTop (𝓝 (pairLimit i j)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hinput (bcf i j)
  have hbnd (i j : ℕ) : pairLimit i j ≤ dyadic i + dyadic j := by
    let Q := (μ : Measure (BackgroundSpec.Point I)).prod uniform
    let f (l : ℕ) (x : BackgroundSpec.Point I × UniformDomain) :=
      A l (SamplerApproxSpec.compactInput 0 x)
    let g := D ∘ site 0
    have hf (l : ℕ) : Measurable (f l) :=
      (A l).continuous.measurable.comp
        (continuous_clipInput.measurable.comp (measurable_siteInput 0))
    have hg : Measurable g := hD.comp (measurable_siteInput 0)
    have he : pairLimit i j = ∫ x, cappedDist (f i x) (f j x) ∂Q := by
      change (∫ x, test i j x ∂(realizationInputLaw μ : Measure _)) = _
      rw [← sampledInput_law μ,
        integral_map measurable_sampledInput.aemeasurable (htest i j).measurable.aestronglyMeasurable]
      change _ = ∫ x, cappedDist (f i x) (f j x) ∂((μ : Measure _).prod uniform)
      rw [← sampled_site_law μ 0]
      have hs : Measurable (fun x : BackgroundSpec.Point I × Path UniformDomain => (x.1, x.2 0)) :=
        measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
      have hm : Measurable (fun x => cappedDist (f i x) (f j x)) :=
        measurable_const.min ((hf i).sub (hf j)).norm
      exact (integral_map (μ := P.toMeasure) hs.aemeasurable hm.aestronglyMeasurable).symm
    rw [he]
    calc
      _ ≤ ∫ x, cappedDist (f i x) (g x) + cappedDist (f j x) (g x) ∂Q := by
        apply integral_mono (integrable_capped (hf i) (hf j))
          ((integrable_capped (hf i) hg).add (integrable_capped (hf j) hg))
        intro x
        change cappedDist (f i x) (f j x) ≤ cappedDist (f i x) (g x) + cappedDist (f j x) (g x)
        rw [capped_symm (f j x) (g x)]
        exact capped_triangle _ _ _
      _ ≤ dyadic i + dyadic j := by
        rw [integral_add (integrable_capped (hf i) hg) (integrable_capped (hf j) hg)]
        exact add_le_add (herr i 0).le (herr j 0).le
  -- Select each cutoff for the whole mapped path law and all current one-site
  -- distance tests. The test errors control transfers to every fixed approximant.
  let good (l k : ℕ) := ∀ i ∈ Finset.range (l + 1), ∀ j ∈ Finset.range (l + 1),
    pairMean i j k < pairLimit i j + dyadic l
  have hgood (l : ℕ) : ∀ᶠ k in atTop, good l k :=
    (eventually_all_finset _).2 fun i _ => (eventually_all_finset _).2 fun j _ =>
      (hpair i j).eventually (gt_mem_nhds (lt_add_of_pos_right _ (dyadic_pos l)))
  let : PseudoMetricSpace (ModelSpec.JointLaw I (Output r)) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  obtain ⟨φ, hφ, hsel, hcon⟩ := choose_cutoffs ν _ joint hν hmap good hgood
  let X (l : ℕ) := A l ∘ Y (φ l)
  have hN : CoreSpec.IsCutoffSequence (fun l => (N (φ l) : ℕ)) :=
    ⟨fun l => (N (φ l)).pos, hμ.2.1.comp hφ.tendsto_atTop⟩
  have hobs : Tendsto (fun l => ShiftLawSpec.ordinaryEmpiricalLaw d (X l) (N (φ l))) atTop
      (𝓝 (ModelSpec.observationLaw joint)) := by
    have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hcon continuous_snd
    change Tendsto (fun l => ModelSpec.observationLaw (ν l (φ l))) atTop
      (𝓝 (ModelSpec.observationLaw joint)) at hp
    simpa only [ν, ordinary_marginal] using hp
  have htight := tight_of_row_limit (N ∘ φ) X hN d _ hobs
  refine ⟨φ, X, hφ, hN, ⟨htight, ?_⟩, hcon, hN.2, hobs⟩
  let Xapprox (j l : ℕ) := A j ∘ Y (φ l)
  apply bounded_test_transfer (N ∘ φ) hN X Xapprox htight
  · intro j ψ
    exact realizationInputPA (N ∘ φ) φ (t ∘ φ) hN.2 hφ.tendsto_atTop
      (ψ.toContinuousMap.comp (A j).toContinuousMap)
  · intro j
    apply (capped_mean_limsup_iff (N ∘ φ) X (Xapprox j) (dyadic j)).2
    intro c hc
    have hsmall : ∀ᶠ l in atTop, dyadic l < (c - dyadic j) / 2 :=
      dyadic_limit.eventually (gt_mem_nhds (by linarith))
    filter_upwards [eventually_ge_atTop j, hsmall] with l hlj hl
    have hs := hsel l l (Finset.mem_range.2 (Nat.lt_succ_self _))
      j (Finset.mem_range.2 (Nat.lt_succ_of_le hlj))
    have hb := hbnd l j
    have heq : pairMean l j (φ l) =
        ∫ n, cappedDist (X l n) (Xapprox j l n)
          ∂(ShiftLimits.ProcessSpec.uniformPrefix (N (φ l)) : Measure ℕ) := by
      have heval := congrArg ProbabilityMeasure.toMeasure
        (row_marginal (N (φ l)) a (Y (φ l)))
      have hv : Measurable (fun x : Input I => cappedDist (A l x) (A j x)) :=
        measurable_const.min ((A l).continuous.measurable.sub (A j).continuous.measurable).norm
      change (∫ x, test l j x ∂(inputLaws (φ l) : Measure _)) = _
      calc
        _ = ∫ x, cappedDist (A l x) (A j x)
            ∂(Measure.map (fun w : Path (Input I) => w 0) (inputLaws (φ l)).toMeasure) :=
          (integral_map (measurable_pi_apply 0).aemeasurable hv.aestronglyMeasurable).symm
        _ = _ := by
          rw [show Measure.map (fun w : Path (Input I) => w 0) (inputLaws (φ l)).toMeasure =
              ((ShiftLimits.ProcessSpec.uniformPrefix (N (φ l))).map (Y (φ l))).toMeasure from heval,
            ProbabilityMeasure.toMeasure_map,
            integral_map (measurable_of_countable _).aemeasurable hv.aestronglyMeasurable]
          rfl
    change (∫ n, cappedDist (X l n) (Xapprox j l n)
      ∂(ShiftLimits.ProcessSpec.uniformPrefix (N (φ l)) : Measure ℕ)) < c
    rw [← heq]
    linarith

end

end ArithmeticShiftLaws
