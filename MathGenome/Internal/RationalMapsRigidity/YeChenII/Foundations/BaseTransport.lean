import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.BaseTransport
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CoefficientLaws
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

namespace YeChenII

open GermSpec ChangeSpec CompactConvergenceSpec BaseTransportSpec

abbrev ModelCoefficientTendstoLocallyL1 :=
  @BaseTransportSpec.ModelCoefficientTendstoLocallyL1

open private chartBorel chartSecondCountable from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
open private homeChart homeChart_equiv chart_open chart_continuous chart_inverse_continuous
  coordinate_holomorphic holomorphic_restrict
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private modelMetric limit_continuous uniform_chart componentwiseNonconstant_of_injOn
  injOn_of_derivative_close from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private coefficientDeriv_of_mem coefficientDeriv_of_not_mem
  ae_coefficientChart ae_target_chart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CoefficientLaws

local instance (M : Model) : BorelSpace M.Point := chartBorel M
local instance (M : Model) : SecondCountableTopology M.Point := chartSecondCountable M
local instance (M : Model) : LocallyCompactSpace M.Point := by
  cases M
  · exact inferInstanceAs (LocallyCompactSpace ℂ)
  · exact inferInstanceAs (LocallyCompactSpace DiskSpec.S)

local instance (M : Model) : IsLocallyFiniteMeasure (area M) := by
  cases M with
  | plane => exact inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℂ))
  | sphere =>
    have : IsFiniteMeasure (area .sphere) := ⟨by
      change DiskSpec.sphericalArea univ < ∞
      rw [sphericalArea_total]
      exact ENNReal.ofReal_lt_top⟩
    infer_instance

local instance (M : Model) : PseudoMetrizableSpace M.Point := by
  obtain ⟨m, ht, _⟩ := modelMetric M
  let := m
  exact ⟨⟨m.toUniformSpace, ht, inferInstance⟩⟩

private theorem lintegral_norm_tendsto {ι X : Type*} [MeasurableSpace X]
    {l : Filter ι} {μ : Measure X} {v : ι → X → ℂ}
    (hm : ∀ᶠ i in l, Integrable (v i) μ)
    (h : Tendsto (fun i => ∫ x, ‖v i x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖v i x‖ₑ ∂μ) l (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at ht
  apply ht.congr'
  filter_upwards [hm] with i hi
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _) hi.aestronglyMeasurable.norm]
  simp only [ofReal_norm]
  apply ENNReal.ofReal_toReal
  exact (hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral).ne

private theorem ae_on_open_of_on_compacts {M : Model} {U : Set M.Point}
    (hU : IsOpen U) {p : M.Point → Prop}
    (h : ∀ K, IsCompact K → K ⊆ U → ∀ᵐ x ∂(area M).restrict K, p x) :
    ∀ᵐ x ∂(area M).restrict U, p x := by
  classical
  have hK (x : U) : ∃ K : Set M.Point, IsCompact K ∧ K ⊆ U ∧ (x : M.Point) ∈ interior K := by
    obtain ⟨K, hK, hxi, hKU⟩ := exists_compact_between
      (isCompact_singleton (x := (x : M.Point))) hU (singleton_subset_iff.mpr x.property)
    exact ⟨K, hK, hKU, hxi (mem_singleton _)⟩
  choose K hc hs hi using hK
  have hcover : U ⊆ ⋃ x : U, interior (K x) := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hi ⟨x, hx⟩⟩
  obtain ⟨t, ht, hsub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    (fun x : U => interior (K x)) (fun _ => isOpen_interior) hcover
  apply ae_restrict_of_ae_restrict_of_subset (hsub.trans (iUnion₂_mono fun _ _ => interior_subset))
  exact (ae_restrict_biUnion_iff _ ht _).mpr fun x _ => h (K x) (hc x) (hs x)

theorem baseTransportCriticalValues : baseTransportCriticalValues_type := by
  intro M N D g ν u hg hn he
  have hD := ((Germs.holomorphic_iff D g).mp hg).1
  have hcrit : ∀ᵐ x ∂area M, x ∉ criticalPoints D g := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using (Null.exceptional_null.1 hg hn).1
  filter_upwards [ae_restrict_mem hD.measurableSet, ae_restrict_of_ae hcrit] with x hx hreg
  exact he ⟨hx, hreg⟩

private theorem localL1_unique {ι : Type*} {M : Model} {l : Filter ι} [l.NeBot]
    {D : Set M.Point} {A B : ι → Set M.Point} {F G : ι → M.Point → ℂ}
    {f g : M.Point → ℂ} (hD : IsOpen D)
    (hF : ModelCoefficientTendstoLocallyL1 l A F D f)
    (hG : ModelCoefficientTendstoLocallyL1 l B G D g)
    (he : ∀ᶠ i in l, F i =ᵐ[(area M).restrict (A i ∩ B i)] G i) :
    f =ᵐ[(area M).restrict D] g := by
  apply ae_on_open_of_on_compacts hD
  intro K hK hKD
  obtain ⟨hf, hFi, hF0⟩ := hF.2 K hK hKD
  obtain ⟨hg, hGi, hG0⟩ := hG.2 K hK hKD
  have hfg := (hf.sub hg).norm
  have hb : ∀ᶠ i in l, (∫ x in K, ‖f x - g x‖ ∂area M) ≤
      (∫ x in K, ‖F i x - f x‖ ∂area M) + (∫ x in K, ‖G i x - g x‖ ∂area M) := by
    filter_upwards [hF.1 K hK hKD, hG.1 K hK hKD, hFi, hGi, he] with i hi hj hIF hIG hEq
    have hEqK := ae_restrict_of_ae_restrict_of_subset (subset_inter hi hj) hEq
    rw [← integral_add (f := fun x => ‖F i x - f x‖)
      (g := fun x => ‖G i x - g x‖) (hIF.sub hf).norm (hIG.sub hg).norm]
    apply integral_mono_ae hfg ((hIF.sub hf).norm.add (hIG.sub hg).norm)
    filter_upwards [hEqK] with x hx
    change ‖f x - g x‖ ≤ ‖F i x - f x‖ + ‖G i x - g x‖
    rw [hx, norm_sub_rev (G i x) (f x)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have ht : Tendsto (fun i => (∫ x in K, ‖F i x - f x‖ ∂area M) +
      (∫ x in K, ‖G i x - g x‖ ∂area M)) l (𝓝 0) := by simpa using hF0.add hG0
  have hzero : (∫ x in K, ‖f x - g x‖ ∂area M) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht hb)
      (integral_nonneg fun _ => norm_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _) hfg).mp hzero
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

private theorem eventually_mapsTo_compact {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : Set M.Point} {W : Set N.Point} {domains : ι → Set M.Point}
    {G : ι → M.Point → N.Point} {g : M.Point → N.Point}
    (h : HolomorphicConvergence l domains G D g) (hW : IsOpen W) (hgW : MapsTo g D W)
    {K : Set M.Point} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∀ᶠ i in l, MapsTo (G i) K W := by
  obtain ⟨m, ht, hd⟩ := modelMetric N
  exact (uniform_chart m ht hd hK ((limit_continuous h).mono hKD) hW
    (c := fun _ => (0 : ℂ)) (fun _ _ => continuousAt_const)
    (hgW.mono_left hKD) (h.2.2.2 K hK hKD)).1


private theorem nonconstant_of_degree_one {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f)
    (hdeg : ∀ x ∈ U, degree f x = 1) : ComponentwiseNonconstant U f := by
  intro x hx he
  obtain ⟨V, W, j, hxV, _, hVU, hV, _, _, _, hinv, _⟩ := Germs.local_inverse hf hx (hdeg x hx)
  have ho := ((Germs.holomorphic_iff V f).mp hV).1
  have hnc := componentwiseNonconstant_of_injOn ho hinv.injOn x hxV
  exact hnc (he.mono (connectedComponentIn_mono x hVU))

/-- On a univalent compact patch the area formula bounds the pullback of a
nonnegative test function by its target integral times an inverse Jacobian bound. -/
private theorem area_pull_bound {M N : Model} {V K : Set M.Point} {L : Set N.Point}
    {f : M.Point → N.Point} {a : ℝ} (hf : Holomorphic V f)
    (hn : ComponentwiseNonconstant V f) (hK : MeasurableSet K) (hKV : K ⊆ V)
    (hi : InjOn f K) (hL : MapsTo f K L) (ha : 0 < a)
    (hder : ∀ x ∈ K, a ≤ derivativeNorm f x) :
    ∀ q : N.Point → ℝ≥0∞, Measurable q →
      (∫⁻ x in K, q (f x) ∂area M) ≤
        (ENNReal.ofReal (a ^ 2))⁻¹ * (∫⁻ y in L, q y ∂area N) := by
  intro q hq
  let c := ENNReal.ofReal (a ^ 2)
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne'
  have hci : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hc0
  have hmul := Change.multiplicity_bound (Change.holomorphic_area hf hn hK hKV)
    1 (by
      intro y
      exact Set.encard_le_one_iff.mpr fun x z hx hz =>
        hi hx.1 hz.1 ((show f x = y from hx.2).trans (show f z = y from hz.2).symm)) q hq
  calc
    (∫⁻ x in K, q (f x) ∂area M) ≤
        ∫⁻ x in K, c⁻¹ * (ENNReal.ofReal (derivativeNorm f x ^ 2) * q (f x)) ∂area M := by
      apply setLIntegral_mono' hK
      intro x hx
      have hc : c ≤ ENNReal.ofReal (derivativeNorm f x ^ 2) := by
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hder x hx, ha])
      calc
        q (f x) = c⁻¹ * (c * q (f x)) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
        _ ≤ _ := mul_le_mul_right (mul_le_mul_left hc _) _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ hci]
      apply mul_le_mul_right
      simpa only [Nat.cast_one, one_mul] using hmul.trans
        (by simpa only [Nat.cast_one, one_mul] using lintegral_mono_set (mapsTo_iff_image_subset.mp hL))



private def phase {M N : Model} (f : M.Point → N.Point) (x : M.Point) : ℂ :=
  star (coefficientDeriv f x) / coefficientDeriv f x

private theorem phase_norm_le {M N : Model} (f : M.Point → N.Point) (x : M.Point) :
    ‖phase f x‖ ≤ 1 := by
  unfold phase
  rw [norm_div, norm_star]
  by_cases h : coefficientDeriv f x = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.mpr h)]

private theorem pull_aestronglyMeasurable {M N : Model} {U K : Set M.Point}
    {f : M.Point → N.Point} {v : N.Point → ℂ}
    (hf : Holomorphic U f) (hK : K ⊆ U) (hv : Measurable v) :
    AEStronglyMeasurable (coefficientPull f v) ((area M).restrict K) := by
  obtain ⟨hm, hp⟩ := coefficientPull_measurable hf
  have hp' : AEMeasurable (phase f) ((area M).restrict U) := by
    change AEMeasurable (fun x => star (coefficientDeriv f x) / coefficientDeriv f x) _
    simpa only [CoefficientSpec.beltramiPullValue, one_mul] using hp
  exact ((hv.comp_aemeasurable hm).mul hp').aestronglyMeasurable.mono_measure
    (Measure.restrict_mono hK le_rfl)

private theorem pull_error_le {M N : Model} {K : Set M.Point} {L : Set N.Point}
    {f : M.Point → N.Point} {C : ℝ≥0∞}
    (harea : ∀ q : N.Point → ℝ≥0∞, Measurable q →
      (∫⁻ x in K, q (f x) ∂area M) ≤ C * (∫⁻ y in L, q y ∂area N))
    {v w : N.Point → ℂ} (hv : Measurable v) (hw : Measurable w) :
    (∫⁻ x in K, ‖coefficientPull f v x - coefficientPull f w x‖ₑ ∂area M) ≤
      C * (∫⁻ y in L, ‖v y - w y‖ₑ ∂area N) := by
  refine (lintegral_mono fun x => ?_).trans (harea _ (hv.sub hw).enorm)
  change ‖v (f x) * phase f x - w (f x) * phase f x‖ₑ ≤ ‖v (f x) - w (f x)‖ₑ
  rw [← sub_mul, ← ofReal_norm, norm_mul, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (phase_norm_le f x))

private theorem lintegral_enorm_sub_triangle {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (a b c : X → ℂ) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (_hc : AEStronglyMeasurable c μ) :
    (∫⁻ x, ‖a x - c x‖ₑ ∂μ) ≤
      (∫⁻ x, ‖a x - b x‖ₑ ∂μ) + (∫⁻ x, ‖b x - c x‖ₑ ∂μ) := by
  rw [← lintegral_add_left' (f := fun x => ‖a x - b x‖ₑ)
    (ha.sub hb).aemeasurable.enorm (fun x => ‖b x - c x‖ₑ)]
  exact lintegral_mono fun x => by
    simpa only [edist_eq_enorm_sub] using edist_triangle (a x) (b x) (c x)

/-- Approximate the limiting target coefficient on the common image compact
by a continuous function and use the area estimates on the two errors. -/
private theorem patch_transport {ι : Type*} {M N : Model} {l : Filter ι}
    {G : ι → M.Point → N.Point} {g : M.Point → N.Point} {K : Set M.Point} {L : Set N.Point}
    {v : ι → N.Point → ℂ} {ν : N.Point → ℂ} {C : ℝ≥0∞}
    (_hL : IsCompact L) (hC : C ≠ ∞)
    (hv : ∀ i, Measurable (v i)) (hν : Measurable ν) (hνI : IntegrableOn ν L (area N))
    (hL1 : Tendsto (fun i => ∫⁻ y in L, ‖v i y - ν y‖ₑ ∂area N) l (𝓝 0))
    (hg : ∃ V, K ⊆ V ∧ Holomorphic V g)
    (hG : ∀ᶠ i in l, ∃ V, K ⊆ V ∧ Holomorphic V (G i))
    (harea : ∀ q : N.Point → ℝ≥0∞, Measurable q →
      (∫⁻ x in K, q (g x) ∂area M) ≤ C * (∫⁻ y in L, q y ∂area N))
    (hareaG : ∀ᶠ i in l, ∀ q : N.Point → ℝ≥0∞, Measurable q →
      (∫⁻ x in K, q (G i x) ∂area M) ≤ C * (∫⁻ y in L, q y ∂area N))
    (hsmooth : ∀ p : N.Point →ᵇ ℂ, Tendsto
      (fun i => ∫⁻ x in K, ‖coefficientPull (G i) p x - coefficientPull g p x‖ₑ ∂area M)
      l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x in K, ‖coefficientPull (G i) (v i) x - coefficientPull g ν x‖ₑ ∂area M)
      l (𝓝 0) := by
  let : IsFiniteMeasure ((area N).restrict L) := isFiniteMeasure_restrict.mpr _hL.measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hc : Continuous (fun d : ℝ≥0∞ => C * (d + d) + (d + C * d)) :=
    (((ENNReal.continuous_const_mul hC).comp (continuous_id.add continuous_id))).add
      (continuous_id.add (ENNReal.continuous_const_mul hC))
  have hn : {d : ℝ≥0∞ | C * (d + d) + (d + C * d) < ε} ∈ 𝓝 0 := by
    have h := hc.continuousAt (Iio_mem_nhds (show C * (0 + 0) + (0 + C * 0) < ε by simpa using hε))
    exact h
  obtain ⟨r, hr, hrε⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hn
  let d : ℝ≥0∞ := min r 1 / 2
  have hd : 0 < d := ENNReal.half_pos (ne_of_gt (lt_min hr zero_lt_one))
  have hdr : d < r := (ENNReal.half_lt_self (ne_of_gt (lt_min hr zero_lt_one))
    (ne_of_lt (min_le_right r 1 |>.trans_lt ENNReal.one_lt_top))).trans_le (min_le_left r 1)
  obtain ⟨p, hp', _⟩ := hνI.exists_boundedContinuous_lintegral_sub_le hd.ne' 
  have hp'' : (∫⁻ y in L, ‖p y - ν y‖ₑ ∂area N) ≤ d := by
    simp only [enorm_sub_rev (p _) (ν _)]
    exact hp'
  have hpd : (∫⁻ y in L, ‖ν y - p y‖ₑ ∂area N) ≤ d := hp'
  obtain ⟨V, hKV, hhg⟩ := hg
  filter_upwards [hG, hareaG, hL1.eventually (Iio_mem_nhds hd), (hsmooth p).eventually
    (Iio_mem_nhds hd)] with i hGi hAi hvi hsi
  obtain ⟨U, hKU, hhGi⟩ := hGi
  have h1 := lintegral_enorm_sub_triangle (coefficientPull (G i) (v i))
    (coefficientPull (G i) p) (coefficientPull g ν)
    (pull_aestronglyMeasurable hhGi hKU (hv i)) (pull_aestronglyMeasurable hhGi hKU p.continuous.measurable)
    (pull_aestronglyMeasurable hhg hKV hν)
  have h2 := lintegral_enorm_sub_triangle (coefficientPull (G i) p)
    (coefficientPull g p) (coefficientPull g ν)
    (pull_aestronglyMeasurable hhGi hKU p.continuous.measurable)
    (pull_aestronglyMeasurable hhg hKV p.continuous.measurable)
    (pull_aestronglyMeasurable hhg hKV hν)
  have h3 := lintegral_enorm_sub_triangle (μ := (area N).restrict L) (v i) ν p
    (hv i).aestronglyMeasurable hν.aestronglyMeasurable p.continuous.measurable.aestronglyMeasurable
  have h4 := (pull_error_le hAi (hv i) p.continuous.measurable).trans
    (mul_le_mul_right (h3.trans (add_le_add hvi.le hpd)) C)
  have h5 := (pull_error_le harea p.continuous.measurable hν).trans (mul_le_mul_right hp'' C)
  exact (h1.trans (add_le_add h4 (h2.trans (add_le_add hsi.le h5)))).trans_lt
    (hrε hdr) |>.le


private theorem uniform_comp_on_compact_range {ι X Y Z : Type*} [TopologicalSpace X]
    [MetricSpace Y] [MetricSpace Z] {l : Filter ι} {F : ι → X → Y} {f : X → Y}
    {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hu : TendstoUniformlyOn F f l K) {p : Y → Z}
    (hp : ∀ y ∈ f '' K, ContinuousAt p y) :
    TendstoUniformlyOn (fun i x => p (F i x)) (fun x => p (f x)) l K := by
  have hL := hK.image_of_continuousOn hf
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδp⟩ := Metric.mem_uniformity_dist.mp
    (hL.uniformContinuousAt_of_continuousAt p hp (Metric.dist_mem_uniformity hε))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with i hi x hx
  exact hδp (hi x hx) (mem_image_of_mem f hx)

private theorem uniformOn_of_model_convergence {ι : Type*} {M N : Model}
    {l : Filter ι} [l.NeBot] {D : Set M.Point} {domains : ι → Set M.Point}
    {G : ι → M.Point → N.Point} {g : M.Point → N.Point}
    (h : HolomorphicConvergence l domains G D g) {K : Set M.Point}
    (hK : IsCompact K) (hKD : K ⊆ D) (p : N.Point → ℂ) (hp : Continuous p) :
    TendstoUniformlyOn (fun i x => p (G i x)) (fun x => p (g x)) l K := by
  obtain ⟨m, ht, hd⟩ := modelMetric N
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(uniform_chart m ht hd hK ((limit_continuous h).mono hKD)
    isOpen_univ (fun _ _ => hp.continuousAt) (mapsTo_univ _ _)
    (h.2.2.2 K hK hKD)).2 ε hε] with i hi x hx
  rw [dist_comm]
  exact hi x hx

private theorem lintegral_uniformlyOn {ι : Type*} {M : Model} {l : Filter ι}
    {K : Set M.Point} (hK : IsCompact K) {F : ι → M.Point → ℂ} {f : M.Point → ℂ}
    (h : TendstoUniformlyOn F f l K) :
    Tendsto (fun i => ∫⁻ x in K, ‖F i x - f x‖ₑ ∂area M) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hc : Tendsto (fun r : ℝ => ENNReal.ofReal r * area M K) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun r : ℝ => ENNReal.ofReal r * area M K) 0 :=
      ((ENNReal.continuous_mul_const (hK.measure_lt_top (μ := area M)).ne).comp
        ENNReal.continuous_ofReal).continuousAt
    simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_mul] using
      h0.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hmul⟩ := (hpos.and (hc.eventually (Iio_mem_nhds hε))).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h r hr] with i hi
  refine le_trans ?_ hmul.le
  rw [← setLIntegral_const]
  apply setLIntegral_mono' hK.isClosed.measurableSet
  intro x hx
  rw [← ofReal_norm, ← dist_eq_norm, dist_comm]
  exact ENNReal.ofReal_le_ofReal (hi x hx).le

private theorem smooth_pull_uniformlyOn {ι : Type*} {M N : Model}
    {l : Filter ι} [l.NeBot] {D : Set M.Point} {domains : ι → Set M.Point}
    {G : ι → M.Point → N.Point} {g : M.Point → N.Point}
    (h : HolomorphicConvergence l domains G D g) {K : Set M.Point}
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hphase : TendstoUniformlyOn (fun i => phase (G i)) (phase g) l K)
    (hc : ContinuousOn (phase g) K) (p : N.Point →ᵇ ℂ) :
    Tendsto (fun i => ∫⁻ x in K, ‖coefficientPull (G i) p x - coefficientPull g p x‖ₑ ∂area M)
      l (𝓝 0) := by
  apply lintegral_uniformlyOn hK
  have hu := uniform_comp_on_compact_range hK
    ((p.continuous.comp_continuousOn ((limit_continuous h).mono hKD)).prodMk hc)
    ((uniformOn_of_model_convergence h hK hKD p p.continuous).prodMk hphase)
    (p := fun z : ℂ × ℂ => z.1 * z.2)
    (fun _ _ => (continuous_fst.mul continuous_snd).continuousAt)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact (tendsto_id.prodMk tendsto_id).eventually
    (Metric.tendstoUniformlyOn_iff.mp hu ε hε)


private theorem density_le_one (M : Model) (z : ℂ) : density M z ≤ 1 := by
  cases M with
  | plane => exact le_rfl
  | sphere =>
    change (1 + ‖z‖ ^ 2)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖z‖] : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2)

open private density_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
open private density_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null

private theorem local_transport {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : Set M.Point} {W : Set N.Point} {domains : ι → Set M.Point}
    {G : ι → M.Point → N.Point} {g : M.Point → N.Point}
    (v : ι → AEEqFun N.Point ℂ ((area N).restrict W)) (ν : AEEqFun N.Point ℂ ((area N).restrict W))
    (h : HolomorphicConvergence l domains G D g)
    (hW : IsOpen W) (hgW : MapsTo g D W)
    (hL1 : ModelCoefficientTendstoLocallyL1 l (fun _ => W) (fun i y => v i y) W ν)
    {x : M.Point} (hx : x ∈ D) (hn : ComponentwiseNonconstant D g)
    (hreg : x ∉ criticalPoints D g)
    (hcx : x ∈ (chart (coefficientChart M)).source)
    (hdx : g x ∈ (chart (coefficientChart N)).source) :
    ∃ K : Set M.Point, IsCompact K ∧ K ⊆ D ∧ x ∈ interior K ∧
      Tendsto (fun i => ∫⁻ y in K, ‖coefficientPull (G i) (v i) y - coefficientPull g ν y‖ₑ ∂area M)
        l (𝓝 0) := by
  let c := coefficientChart M
  let d := coefficientChart N
  let z := chart c x
  let F := fun i => coordinateMap c d (G i)
  let f := coordinateMap c d g
  let E := coordinateDomain c d D g
  let e := homeChart c
  have he : e.toPartialEquiv = chart c := homeChart_equiv c
  have hex : x ∈ e.source := by rw [← he] at hcx; exact hcx
  have hg := holomorphicLimit h
  have hE := coordinate_holomorphic hg c d
  have hz : z ∈ E := ⟨(chart c).map_source hcx, by
    change (chart c).symm (chart c x) ∈ D ∩ g ⁻¹' (chart d).source
    rw [(chart c).left_inv hcx]
    exact ⟨hx, hdx⟩⟩
  obtain ⟨L, hL, hlim, hLW⟩ := exists_compact_between
    (isCompact_singleton (x := g x)) (hW.inter (chart_open d))
    (singleton_subset_iff.mpr ⟨hgW hx, hdx⟩)
  have hzL : g x ∈ interior L := hlim (mem_singleton _)
  let A := deriv f z
  have hA : A ≠ 0 := fun hnz =>
    hreg ((Germs.derivative_order c d hg hn hx hcx hdx).2.mpr hnz)
  have hApos := norm_pos_iff.mpr hA
  have hcont : ContinuousAt (deriv f) z :=
    (((Germs.holomorphic_iff D g).mp hg).2 x hx |>.2 c d hcx hdx).analyticAt.deriv.continuousAt
  have hzpre : ∀ᶠ w in 𝓝 z, g ((chart c).symm w) ∈ interior L := by
    have hi := (chart_inverse_continuous c hz.1).tendsto
    rw [(chart c).left_inv hcx] at hi
    exact (((Germs.holomorphic_iff D g).mp hg).2 x hx |>.1.tendsto.comp hi)
      (isOpen_interior.mem_nhds hzL)
  have hzder : ∀ᶠ w in 𝓝 z, ‖deriv f w - A‖ < ‖A‖ / 4 := by
    have hball : ∀ᶠ w in 𝓝 z, deriv f w ∈ Metric.ball A (‖A‖ / 4) :=
      hcont.tendsto (Metric.ball_mem_nhds A (by positivity))
    exact hball.mono fun _ hw => by simpa only [Metric.mem_ball, dist_eq_norm] using hw
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ E ∧ g ((chart c).symm w) ∈ interior L ∧
      ‖deriv f w - A‖ < ‖A‖ / 4 := (show ∀ᶠ w in 𝓝 z, w ∈ E from
        hE.1.mem_nhds hz).and (hzpre.and hzder)
  obtain ⟨r, hr, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let B := Metric.closedBall z r
  let U := (chart c).symm '' Metric.ball z r
  let K := (chart c).symm '' Metric.closedBall z (r / 2)
  have hKB : Metric.closedBall z (r / 2) ⊆ B :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hKt : Metric.closedBall z (r / 2) ⊆ (chart c).target :=
    fun w hw => (hB (hKB hw)).1.1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (fun w hw => (chart_inverse_continuous c (hKt hw)).continuousWithinAt)
  have hKnd : K ∈ 𝓝 x := by
    have hz' : z = e x := by change chart c x = e x; rw [← he]; rfl
    have hze : z ∈ e.symm.source := hz' ▸ e.map_source hex
    have hh := e.symm.image_mem_nhds hze
      (Metric.closedBall_mem_nhds z (by positivity : 0 < r / 2))
    rw [hz', e.left_inv hex, ← hz'] at hh
    change (chart c).symm '' Metric.closedBall z (r / 2) ∈ 𝓝 x
    rw [← he]
    exact hh
  have hKtU : K ⊆ U := image_mono (Metric.closedBall_subset_ball (by linarith))
  have hUt : Metric.ball z r ⊆ (chart c).target :=
    fun w hw => (hB (Metric.ball_subset_closedBall hw)).1.1
  have hUo : IsOpen U := by
    change IsOpen ((chart c).symm '' Metric.ball z r)
    rw [← he]
    exact e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (by simpa only [he] using hUt)
  have hKD : K ⊆ D := by
    rintro y ⟨w, hw, rfl⟩
    exact (hB (hKB hw)).1.2.1
  have hgL : MapsTo g K (interior L) := by
    rintro y ⟨w, hw, rfl⟩
    exact (hB (hKB hw)).2.1
  have hGL' : ∀ᶠ i in l, MapsTo (G i) K L := by
    obtain ⟨m, ht, hd⟩ := modelMetric N
    exact ((uniform_chart m ht hd hK ((limit_continuous h).mono hKD) isOpen_interior
      (c := fun _ => (0 : ℂ)) (fun _ _ => continuousAt_const) hgL
      (h.2.2.2 K hK hKD)).1).mono fun _ hm => hm.mono_right interior_subset
  have hdc := coordinateDerivativeConvergence h c d 1
  have henne := hdc.1 B (isCompact_closedBall _ _) fun w hw => (hB hw).1
  have hdconv : ∀ ε > 0, ∀ᶠ i in l, ∀ w ∈ B, dist (deriv (F i) w) (deriv f w) < ε := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      hdc.2 B (isCompact_closedBall _ _) (fun w hw => (hB hw).1)
  let dweight := fun y : N.Point => density N (chart d y)
  have hweight : ContinuousOn dweight L := by
    apply (density_continuous N).comp_continuousOn
    intro y hy
    exact (chart_continuous d (hLW hy).2).continuousWithinAt
  obtain ⟨b, hb, hbmin⟩ := hL.exists_isMinOn ⟨g x, interior_subset hzL⟩ hweight
  let a := (‖A‖ / 2) * dweight b
  have ha : 0 < a := mul_pos (by positivity) (density_pos N _)
  have regular {V : Set M.Point} {k : M.Point → N.Point}
      (hk : Holomorphic V k) (hsub : B ⊆ coordinateDomain c d V k)
      (hclose : ∀ w ∈ B, ‖deriv (coordinateMap c d k) w - A‖ ≤ ‖A‖ / 2)
      (hkL : MapsTo k K L) :
      Holomorphic U k ∧ ComponentwiseNonconstant U k ∧ InjOn k K ∧
      ∀ y ∈ K, a ≤ derivativeNorm k y := by
    have hUV : U ⊆ V := by
      rintro y ⟨w, hw, rfl⟩
      exact (hsub (Metric.ball_subset_closedBall hw)).2.1
    have hkU := holomorphic_restrict hk hUo hUV
    have hI := injOn_of_derivative_close (convex_closedBall z r) hA
      (fun w hw => (coordinate_holomorphic hk c d).2 w (hsub hw)) hclose
    have hIU : InjOn k U := by
      rintro y ⟨u, hu, rfl⟩ y' ⟨w, hw, rfl⟩ hEq
      exact congrArg (chart c).symm (hI (Metric.ball_subset_closedBall hu)
        (Metric.ball_subset_closedBall hw) (congrArg (chart d) hEq))
    refine ⟨hkU, componentwiseNonconstant_of_injOn hUo hIU, hIU.mono hKtU, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    have hwB := hKB hw
    have hwc := (hsub hwB).1
    rw [Germs.derivative_norm_in_charts c d hk (hsub hwB).2.1
      ((chart c).map_target hwc) (hsub hwB).2.2, (chart c).right_inv hwc]
    have hdl : ‖A‖ / 2 ≤ ‖deriv (coordinateMap c d k) w‖ := by
      have htriangle := norm_le_insert' A (deriv (coordinateMap c d k) w)
      have hclose' := hclose w hwB
      rw [norm_sub_rev] at hclose'
      linarith
    have hwL := hbmin (hkL (mem_image_of_mem (chart c).symm hw))
    have hdpos := density_pos M w
    apply (le_div_iff₀ hdpos).mpr
    refine (mul_le_of_le_one_right ha.le (density_le_one M w)).trans ?_
    exact mul_le_mul hdl hwL (density_pos N _).le (norm_nonneg _)
  have hgreg := regular hg (fun w hw => (hB hw).1)
    (fun w hw => (hB hw).2.2.le.trans (by linarith)) (hgL.mono_right interior_subset)
  have hGgreen : ∀ᶠ i in l, B ⊆ coordinateDomain c d (domains i) (G i) ∧
      Holomorphic U (G i) ∧ ComponentwiseNonconstant U (G i) ∧ InjOn (G i) K ∧
      ∀ y ∈ K, a ≤ derivativeNorm (G i) y := by
    filter_upwards [h.2.1, henne, hGL', hdconv (‖A‖ / 4) (by positivity)] with i hi hBi hLi hDi
    refine ⟨hBi, regular hi hBi (fun w hw => ?_) hLi⟩
    have h1 := hDi w hw
    have h2 := (hB hw).2.2
    rw [dist_eq_norm] at h1
    change ‖deriv (F i) w - A‖ ≤ ‖A‖ / 2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (deriv f w) _).trans (by linarith)
  have hphaseEq {k : M.Point → N.Point} (hs : ∀ y ∈ K, k y ∈ (chart d).source) :
      EqOn (phase k) (fun y => star (deriv (coordinateMap c d k) (chart c y)) /
        deriv (coordinateMap c d k) (chart c y)) K := by
    rintro y ⟨w, hw, rfl⟩
    unfold phase
    rw [coefficientDeriv_of_mem ((chart c).map_target (hKt hw))
      (hs _ (mem_image_of_mem (chart c).symm hw))]
  have hpge := hphaseEq (fun y hy => (hLW (interior_subset (hgL hy))).2)
  have hpGe : ∀ᶠ i in l, EqOn (phase (G i)) (fun y => star (deriv (F i) (chart c y)) /
      deriv (F i) (chart c y)) K :=
    hGL'.mono fun _ hm => hphaseEq fun _ hy => (hLW (hm hy)).2
  have hdercont : ContinuousOn (deriv f) B := by
    intro w hw
    have hdiff : DifferentiableOn ℂ f E := fun w hw => (hE.2 w hw).differentiableWithinAt
    exact (hdiff.analyticOnNhd hE.1 w (hB hw).1).deriv.continuousAt.continuousWithinAt
  have hdu : TendstoUniformlyOn (fun i => deriv (F i)) (deriv f) l B := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact (hdconv ε hε).mono fun _ hi w hw => by rw [dist_comm]; exact hi w hw
  have hgB_ne : ∀ w ∈ B, deriv f w ≠ 0 := by
    intro w hw hzero
    have hh := (hB hw).2.2
    rw [hzero, zero_sub, norm_neg] at hh
    linarith
  have hpc : ∀ t ∈ deriv f '' B, ContinuousAt (fun t : ℂ => star t / t) t := by
    rintro t ⟨w, hw, rfl⟩
    exact Complex.continuous_conj.continuousAt.div continuousAt_id (hgB_ne w hw)
  have hpcu := uniform_comp_on_compact_range (isCompact_closedBall z r) hdercont hdu hpc
  have hcK : MapsTo (chart c) K B := by
    rintro y ⟨w, hw, rfl⟩
    rw [(chart c).right_inv (hKt hw)]
    exact hKB hw
  have hph : TendstoUniformlyOn (fun i => phase (G i)) (phase g) l K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hpGe, Metric.tendstoUniformlyOn_iff.mp hpcu ε hε] with i heq hdist y hy
    rw [heq hy, hpge hy]
    exact hdist _ (hcK hy)
  have hphc : ContinuousOn (phase g) K := by
    have hcc : ContinuousOn (chart c) K := by
      have hsub : K ⊆ (chart c).source := by
        rintro y ⟨w, hw, rfl⟩
        exact (chart c).map_target (hKt hw)
      rw [← he] at hsub ⊢
      exact e.continuousOn.mono hsub
    have hdK := hdercont.comp hcc hcK
    exact ((Complex.continuous_conj.comp_continuousOn hdK).div hdK
      (fun y hy => hgB_ne _ (hcK hy))).congr hpge
  obtain ⟨hνI, hvI, hv0⟩ := hL1.2 L hL (hLW.trans inter_subset_left)
  have hL0 := lintegral_norm_tendsto (μ := (area N).restrict L)
    (v := fun i (y : N.Point) => v i y - ν y) (hvI.mono fun _ hi => hi.sub hνI) hv0
  refine ⟨K, hK, hKD, mem_interior_iff_mem_nhds.mpr hKnd, ?_⟩
  exact patch_transport hL (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne')
    (fun i => (v i).measurable) ν.measurable hνI hL0 ⟨U, hKtU, hgreg.1⟩
    (hGgreen.mono fun _ hh => ⟨U, hKtU, hh.2.1⟩)
    (area_pull_bound hgreg.1 hgreg.2.1 hK.isClosed.measurableSet hKtU hgreg.2.2.1
      (hgL.mono_right interior_subset) ha hgreg.2.2.2)
    ((hGgreen.and hGL').mono fun _ ⟨hh, hm⟩ => area_pull_bound hh.2.1 hh.2.2.1
      hK.isClosed.measurableSet hKtU hh.2.2.2.1 hm ha hh.2.2.2.2)
    (smooth_pull_uniformlyOn h hK hKD hph hphc)


private theorem degree_one_of_chart_derivative {M N : Model} {V : Set M.Point}
    {f : M.Point → N.Point} {x : M.Point} {c : M.Chart} {d : N.Chart}
    (hf : Holomorphic V f) (hx : x ∈ V) (hc : x ∈ (chart c).source)
    (hd : f x ∈ (chart d).source)
    (hder : deriv (coordinateMap c d f) (chart c x) ≠ 0) :
    degree f x = 1 := by
  let F := coordinateMap c d f
  let z := chart c x
  have hA := ((Germs.holomorphic_iff V f).mp hf).2 x hx |>.2 c d hc hd
  have hana : AnalyticAt ℂ F z := hA.analyticAt
  have h0 : analyticOrderAt (deriv F) z = 0 := hana.deriv.analyticOrderAt_eq_zero.mpr hder
  have hsub : AnalyticAt ℂ (fun w => F w - F z) z := hana.sub analyticAt_const
  have hone := (analyticOrderAt_deriv_eq_iff (n := 0) hsub (sub_self (F z))).mpr
    (by simpa only [deriv_sub_const_fun, Nat.cast_zero] using h0)
  have hdeg := Germs.degree_in_charts c d hf hx hc hd
  have he : F z = chart d (f x) := by unfold F z coordinateMap; rw [(chart c).left_inv hc]
  rw [← hdeg]
  change analyticOrderNatAt (fun w => F w - chart d (f x)) z = 1
  rw [← he, analyticOrderNatAt, hone]
  rfl

private theorem pull_ae_bound {M N : Model} {U : Set M.Point} {W : Set N.Point}
    {f : M.Point → N.Point} {v : N.Point → ℂ} (hf : Holomorphic U f)
    (hW : IsOpen W) (hfW : MapsTo f U W) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ᵐ y ∂(area N).restrict W, ‖v y‖ ≤ C) :
    ∀ᵐ x ∂(area M).restrict U, ‖coefficientPull f v x‖ ≤ C := by
  let c := coefficientChart M
  let d := coefficientChart N
  let F := coordinateMap c d f
  let E := coordinateDomain c d U f
  let A := E ∩ (deriv F) ⁻¹' ({0}ᶜ)
  let V := (chart c).symm '' A
  have hE := coordinate_holomorphic hf c d
  have hEA : A ⊆ E := inter_subset_left
  have hder : ContinuousOn (deriv F) E := by
    intro z hz
    have hdiff : DifferentiableOn ℂ F E := fun z hz => (hE.2 z hz).differentiableWithinAt
    exact (hdiff.analyticOnNhd hE.1 z hz).deriv.continuousAt.continuousWithinAt
  have hAo : IsOpen A := hder.isOpen_inter_preimage hE.1 isOpen_compl_singleton
  have hAt : A ⊆ (chart c).target := fun z hz => (hEA hz).1
  have hVo : IsOpen V := by
    change IsOpen ((chart c).symm '' A)
    rw [← homeChart_equiv c] at hAt ⊢
    exact (homeChart c).isOpen_image_symm_of_subset_target hAo hAt
  have hVU : V ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hEA hz).2.1
  have hVg := holomorphic_restrict hf hVo hVU
  have hdeg : ∀ x ∈ V, degree f x = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    apply degree_one_of_chart_derivative hVg (mem_image_of_mem _ hz)
      ((chart c).map_target (hAt hz)) (hEA hz).2.2
    rw [(chart c).right_inv (hAt hz)]
    exact hz.2
  have hbound := (coefficientPull_norm v hVg (nonconstant_of_degree_one hVg hdeg)
    hW (hfW.mono_left hVU)).2 C hv
  have hUo := ((Germs.holomorphic_iff _ _).mp hf).1
  apply (ae_restrict_iff' hUo.measurableSet).mpr
  filter_upwards [(ae_restrict_iff' hVo.measurableSet).mp hbound] with x hx hxU
  by_cases hmem : x ∈ V
  · exact hx hmem
  have hz : coefficientDeriv f x = 0 := by
    by_cases hcharts : x ∈ (chart c).source ∧ f x ∈ (chart d).source
    · rw [coefficientDeriv_of_mem hcharts.1 hcharts.2]
      by_contra hnz
      apply hmem
      refine ⟨chart c x, ⟨⟨(chart c).map_source hcharts.1, ?_⟩, hnz⟩,
        (chart c).left_inv hcharts.1⟩
      change (chart c).symm (chart c x) ∈ U ∩ f ⁻¹' (chart d).source
      rw [(chart c).left_inv hcharts.1]
      exact ⟨hxU, hcharts.2⟩
    · exact coefficientDeriv_of_not_mem hcharts
  change ‖v (f x) * (star (coefficientDeriv f x) / coefficientDeriv f x)‖ ≤ C
  simpa only [hz, div_zero, mul_zero, norm_zero] using hC

private theorem limit_ae_bound {ι : Type*} {M : Model} {l : Filter ι} [l.NeBot]
    {W : Set M.Point} {v : ι → M.Point → ℂ} {ν : M.Point → ℂ} {C : ℝ}
    (hW : IsOpen W) (hC : 0 ≤ C) (hv : ∀ᶠ i in l, ∀ᵐ x ∂(area M).restrict W, ‖v i x‖ ≤ C)
    (hL1 : ModelCoefficientTendstoLocallyL1 l (fun _ => W) v W ν) :
    ∀ᵐ x ∂(area M).restrict W, ‖ν x‖ ≤ C := by
  apply ae_on_open_of_on_compacts hW
  intro K hK hKW
  obtain ⟨hνI, hvI, h0⟩ := hL1.2 K hK hKW
  let err := fun x => max (‖ν x‖ - C) 0
  have he0 : ∀ x, 0 ≤ err x := fun _ => le_max_right _ _
  have heI : Integrable err ((area M).restrict K) := by
    have hm : AEMeasurable (fun x => ‖ν x‖ - C) ((area M).restrict K) :=
      hνI.aestronglyMeasurable.aemeasurable.norm.sub aemeasurable_const
    refine hνI.norm.mono' (hm.max aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (he0 x)]
    exact max_le (sub_le_self _ hC) (norm_nonneg _)
  have he : ∀ᶠ i in l, (∫ x in K, err x ∂area M) ≤ (∫ x in K, ‖v i x - ν x‖ ∂area M) := by
    filter_upwards [hvI, hv] with i hi hb
    apply integral_mono_ae heI (hi.sub hνI).norm
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKW hb] with x hx
    change max (‖ν x‖ - C) 0 ≤ ‖v i x - ν x‖
    apply max_le _ (norm_nonneg _)
    have htri := norm_le_insert' (ν x) (v i x)
    rw [norm_sub_rev] at htri
    linarith
  have hezero := le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds h0 he) (integral_nonneg he0)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ he0) heI).mp hezero] with x hx
  have := le_max_left (‖ν x‖ - C) 0
  change max (‖ν x‖ - C) 0 = 0 at hx
  linarith


/-- A finite cover handles a compact subset of the good locus; the uniform
bound controls the integral on the small remainder. -/
private theorem lintegral_compact_of_local {ι : Type*} {M : Model} {l : Filter ι}
    {K : Set M.Point} (hK : IsCompact K) {E : ι → M.Point → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hbound : ∀ᶠ i in l, ∀ᵐ x ∂(area M).restrict K, E i x ≤ C)
    {p : M.Point → Prop} (hgood : ∀ᵐ x ∂(area M).restrict K, p x)
    (hloc : ∀ x ∈ K, p x → ∃ L : Set M.Point, x ∈ interior L ∧
      Tendsto (fun i => ∫⁻ y in L, E i y ∂area M) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x in K, E i x ∂area M) l (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε₂ := ENNReal.half_pos hε.ne'
  have hne : {d : ℝ≥0∞ | C * d < ε / 2} ∈ 𝓝 0 := by
    have h := (ENNReal.continuous_const_mul hC).continuousAt (Iio_mem_nhds
      (show C * 0 < ε / 2 by simpa only [mul_zero] using hε₂))
    exact h
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hne
  let s : Set M.Point := {x | ¬ p x}
  let B := toMeasurable ((area M).restrict K) s
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : area M (K ∩ B) = 0 := by
    have hnull : (area M).restrict K s = 0 := ae_iff.mp hgood
    rw [inter_comm, ← Measure.restrict_apply hB, measure_toMeasurable]
    exact hnull
  let A := K \ B
  have hA : MeasurableSet A := hK.isClosed.measurableSet.diff hB
  obtain ⟨Q, hQA, hQ, hAQ⟩ := hA.exists_isCompact_sdiff_lt
    ((measure_mono (sdiff_subset (s := K) (t := B))).trans_lt
      (hK.measure_lt_top (μ := area M))).ne hδ.ne'
  have hQK : Q ⊆ K := hQA.trans sdiff_subset
  have hrem : area M (K \ Q) < δ := by
    have hs : K \ Q ⊆ (A \ Q) ∪ (K ∩ B) := by
      intro x hx
      by_cases hb : x ∈ B
      · exact Or.inr ⟨hx.1, hb⟩
      · exact Or.inl ⟨⟨hx.1, hb⟩, hx.2⟩
    refine ((measure_mono hs).trans (measure_union_le _ _)).trans_lt ?_
    rwa [hB0, add_zero]
  have hpQ (x : Q) : p x := by
    by_contra hn
    exact (hQA x.property).2 (subset_toMeasurable _ _ hn)
  choose L hxi hlim using fun x : Q => hloc x (hQK x.property) (hpQ x)
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' (fun x hx => interior (L ⟨x, hx⟩))
    (fun x hx => isOpen_interior.mem_nhds (hxi ⟨x, hx⟩))
  have hcover : Q ⊆ ⋃ x ∈ t, L x := ht.trans (iUnion₂_mono fun _ _ => interior_subset)
  have hsum : Tendsto (fun i => ∑ x ∈ t, ∫⁻ y in L x, E i y ∂area M) l (𝓝 0) := by
    simpa using tendsto_finsetSum t (fun x _ => hlim x)
  filter_upwards [hbound, hsum.eventually (Iio_mem_nhds hε₂)] with i hi hsmall
  have hQint : (∫⁻ x in Q, E i x ∂area M) ≤ ∑ x ∈ t, ∫⁻ y in L x, E i y ∂area M := by
    refine (lintegral_mono_set hcover).trans ?_
    change (∫⁻ x in ⋃ y ∈ (↑t : Set Q), L y, E i x ∂area M) ≤ _
    rw [biUnion_eq_iUnion, ← Finset.tsum_subtype']
    exact lintegral_iUnion_le (μ := area M) (fun x : (t : Set Q) => L x) (E i)
  have htail : (∫⁻ x in K \ Q, E i x ∂area M) ≤ C * area M (K \ Q) := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset sdiff_subset hi)
  have htail' : C * area M (K \ Q) < ε / 2 := hδε hrem
  calc
    (∫⁻ x in K, E i x ∂area M) ≤
        (∫⁻ x in Q, E i x ∂area M) + (∫⁻ x in K \ Q, E i x ∂area M) := by
      have hsub : K ⊆ Q ∪ (K \ Q) := fun x hx => by
        by_cases h : x ∈ Q
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hQint.trans hsmall.le) (htail.trans htail'.le)
    _ = ε := ENNReal.add_halves ε

theorem baseTransport : baseTransport_type := by
  intro ι M N l _ D W domains G g v ν h hn hW hgW hbound hL1
  obtain ⟨C, hC, hv⟩ := hbound
  have hg := holomorphicLimit h
  have hν := limit_ae_bound hW hC hv hL1
  have hdom : LimitSpec.EventuallyContainsCompacts l (fun i => domains i ∩ G i ⁻¹' W) D := by
    intro K hK hKD
    filter_upwards [h.2.2.1 K hK hKD, eventually_mapsTo_compact h hW hgW hK hKD] with i hd hw x hx
    exact ⟨hd hx, hw hx⟩
  refine ⟨hdom, fun K hK hKD => ?_⟩
  let : IsFiniteMeasure ((area M).restrict K) :=
    isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := area M)).ne
  have hνP := ae_restrict_of_ae_restrict_of_subset hKD
    (pull_ae_bound hg hW hgW hC hν)
  have hνM := pull_aestronglyMeasurable hg hKD ν.measurable
  have hνI : IntegrableOn (coefficientPull g ν) K (area M) :=
    (integrable_const C).mono hνM (by simpa only [Real.norm_of_nonneg hC] using hνP)
  have hvP : ∀ᶠ i in l, ∀ᵐ x ∂(area M).restrict K, ‖coefficientPull (G i) (v i) x‖ ≤ C := by
    filter_upwards [h.2.1, hv, hdom K hK hKD] with i hGi hvi hKi
    have hGiC := (Germs.holomorphic_iff (domains i) (G i)).mp hGi
    have hA : IsOpen (domains i ∩ G i ⁻¹' W) := by
      have hc : ContinuousOn (G i) (domains i) := fun x hx => (hGiC.2 x hx).1.continuousWithinAt
      exact hc.isOpen_inter_preimage hGiC.1 hW
    have hGA := holomorphic_restrict hGi hA inter_subset_left
    exact ae_restrict_of_ae_restrict_of_subset hKi
      (pull_ae_bound hGA hW (fun _ hx => hx.2) hC hvi)
  have hvM : ∀ᶠ i in l, AEStronglyMeasurable (coefficientPull (G i) (v i))
      ((area M).restrict K) := by
    filter_upwards [h.2.1, h.2.2.1 K hK hKD] with i hGi hKi
    exact pull_aestronglyMeasurable hGi hKi (v i).measurable
  have hvI : ∀ᶠ i in l, IntegrableOn (coefficientPull (G i) (v i)) K (area M) := by
    filter_upwards [hvP, hvM] with i hbi hmi
    exact (integrable_const C).mono hmi (by simpa only [Real.norm_of_nonneg hC] using hbi)
  refine ⟨hνI, hvI, ?_⟩
  let p := fun x => x ∉ criticalPoints D g ∧
    x ∈ (chart (coefficientChart M)).source ∧ g x ∈ (chart (coefficientChart N)).source
  have hcrit : ∀ᵐ x ∂area M, x ∉ criticalPoints D g := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using (Null.exceptional_null.1 hg hn).1
  have hp : ∀ᵐ x ∂(area M).restrict K, p x := by
    filter_upwards [ae_restrict_of_ae hcrit, ae_restrict_of_ae (ae_coefficientChart M),
      ae_restrict_of_ae_restrict_of_subset hKD (ae_target_chart hg hn)] with x hxc hxsrc hxtgt
    exact ⟨hxc, hxsrc, hxtgt⟩
  let E := fun i x => ‖coefficientPull (G i) (v i) x - coefficientPull g ν x‖ₑ
  have hEbound : ∀ᶠ i in l, ∀ᵐ x ∂(area M).restrict K, E i x ≤ ENNReal.ofReal (C + C) := by
    filter_upwards [hvP] with i hi
    filter_upwards [hi, hνP] with x huv hu
    change ‖coefficientPull (G i) (v i) x - coefficientPull g ν x‖ₑ ≤ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add huv hu))
  have he0 := lintegral_compact_of_local hK ENNReal.ofReal_ne_top hEbound hp fun x hx hxgood => by
    obtain ⟨L, _, _, hLi, hLL⟩ := local_transport v ν h hW hgW hL1 (hKD hx)
      hn hxgood.1 hxgood.2.1 hxgood.2.2
    exact ⟨L, hLi, hLL⟩
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp he0
  simp only [ENNReal.toReal_zero, Function.comp_def] at ht
  apply ht.congr'
  filter_upwards [hvM] with i hi
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x =>
    ‖CoefficientLawsSpec.coefficientPull (G i) (v i) x - CoefficientLawsSpec.coefficientPull g ν x‖)
      (ae_of_all _ fun _ => norm_nonneg _) (hi.sub hνM).norm]
  simp only [E, ofReal_norm]

theorem baseTransportLocallyUnivalent : baseTransportLocallyUnivalent_type := by
  intro ι M N l _ D W domains G g v ν h hdeg hW hmaps hbound hL1
  exact baseTransport v ν h (nonconstant_of_degree_one (holomorphicLimit h) hdeg)
    hW hmaps hbound hL1

theorem baseTransportIntertwining : baseTransportIntertwining_type := by
  intro ι M N l _ D W domains src G g v ν u μ h hdeg hW hmaps hbound hv hu he
  exact localL1_unique h.1 hu
    (baseTransportLocallyUnivalent v ν h hdeg hW hmaps hbound hv) he

end YeChenII
