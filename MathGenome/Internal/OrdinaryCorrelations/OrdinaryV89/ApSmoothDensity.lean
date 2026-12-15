import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSmoothDensity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

open scoped ContDiff ENNReal Manifold
open Set Function MeasureTheory Filter Topology
open Specs.OrdinaryV89.ApBoxOuter Specs.OrdinaryV89.ApSmoothDensity

namespace OrdinaryV89.ApSmoothDensity

theorem density_bounds : DensityBounds := by
  intro d U K ρ hρ hpos hK hKU
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, zero_lt_one, by simp⟩
  obtain ⟨x, hx, hxMin⟩ := hK.exists_isMinOn hne (hρ.mono hKU)
  obtain ⟨y, hy, hyMax⟩ := hK.exists_isMaxOn hne (hρ.mono hKU)
  exact ⟨ρ x, ρ y, hpos x (hKU hx), fun _ hz => ⟨hxMin hz, hyMax hz⟩⟩

/-- Approximate simple functions by applying a compact/open cutoff to each indicator. -/
private theorem dense_of_cutoffs {X F : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) [μ.Regular] {P : (X → F) → Prop}
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hbump : ∀ {K V : Set X}, IsCompact K → IsOpen V → K ⊆ V → ∀ c : F,
      ∃ χ : X → ℝ, Continuous χ ∧ range χ ⊆ Icc 0 1 ∧ support χ ⊆ V ∧
        EqOn χ 1 K ∧ P (fun x => χ x • c))
    {p : ℝ≥0∞} (hp : p ≠ ⊤) {f : X → F} (hf : MemLp f p μ.completion)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : X → F, P g ∧ eLpNorm (f - g) p μ.completion < ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  suffices ∃ g : X → F, eLpNorm (f - g) p μ.completion ≤ δ ∧ P g by
    obtain ⟨g, herr, hg⟩ := this
    exact ⟨g, hg, herr.trans_lt hδε⟩
  refine MemLp.induction_dense (μ := μ.completion) hp P ?_ hadd hf hδ.ne'
  intro c S hS hSfin η hη
  obtain ⟨r, hr, hsmall⟩ := exists_eLpNorm_indicator_le
    (μ := μ.completion) hp c hη
  have hhalf : ((r : ℝ≥0∞) / 2) ≠ 0 :=
    (ENNReal.half_pos (ENNReal.coe_pos.mpr hr).ne').ne'
  let S₀ : Set X := S
  let T := toMeasurable μ S₀
  have hT : MeasurableSet T := measurableSet_toMeasurable μ S
  have hTS₀ : T =ᵐ[μ] S₀ :=
    NullMeasurableSet.toMeasurable_ae_eq (show NullMeasurableSet S₀ μ from hS)
  have hTS : T =ᵐ[μ.completion] S := hTS₀
  have hTfin : μ T ≠ ⊤ := by
    change μ (toMeasurable μ S₀) ≠ ⊤
    rw [measure_toMeasurable]
    exact hSfin.ne
  obtain ⟨K, hKT, hK, hKclosed, hTK⟩ :=
    hT.exists_isCompact_isClosed_sdiff_lt hTfin hhalf
  obtain ⟨V, hKV, hV, _, hVK⟩ :=
    hKclosed.measurableSet.exists_isOpen_sdiff_lt (μ := μ) hK.measure_lt_top.ne hhalf
  obtain ⟨χ, hχ, hχrange, hχV, hχK, hP⟩ := hbump hK hV hKV c
  let g₀ : X → F := fun x => χ x • c
  let g : NullMeasurableSpace X μ → F := g₀
  let A := (T \ K) ∪ (V \ K)
  have hAm : MeasurableSet A := (hT.diff hKclosed.measurableSet).union
    (hV.measurableSet.diff hKclosed.measurableSet)
  have hA : μ.completion A ≤ r := by
    rw [Measure.completion_apply, ← ENNReal.add_halves (r : ℝ≥0∞)]
    exact (measure_union_le _ _).trans (add_le_add hTK.le hVK.le)
  have hgm₀ : StronglyMeasurable g₀ := (hχ.smul continuous_const).stronglyMeasurable
  let m := NullMeasurableSpace.instMeasurableSpace (μ := μ)
  have hgm' : StronglyMeasurable[m] g := hgm₀.mono (fun _ hs => hs.nullMeasurableSet)
  have hgm : AEStronglyMeasurable[m] g μ.completion := hgm'.aestronglyMeasurable
  have hTm : @MeasurableSet (NullMeasurableSpace X μ) _ T := hT.nullMeasurableSet
  have heq : T.indicator (fun _ => c) =ᵐ[μ.completion] S.indicator (fun _ => c) :=
    indicator_ae_eq_of_ae_eq_set hTS
  refine ⟨g, ?_, hP⟩
  rw [← eLpNorm_congr_ae (p := p) (EventuallyEq.rfl.sub heq)]
  refine (eLpNorm_mono (hgm.sub (aestronglyMeasurable_const.indicator hTm))
    (g := A.indicator (fun _ => c)) ?_).trans
    (hsmall A hA hAm.nullMeasurableSet.nullMeasurableSet)
  intro x
  change ‖χ x • c - T.indicator (fun _ => c) x‖ ≤ ‖A.indicator (fun _ => c) x‖
  by_cases hxK : x ∈ K
  · simp [hχK hxK, hKT hxK]
  have hχbound := hχrange (mem_range_self x)
  by_cases hxT : x ∈ T
  · have hxA : x ∈ A := Or.inl ⟨hxT, hxK⟩
    simp only [indicator_of_mem hxT, indicator_of_mem hxA]
    rw [show χ x • c - c = (χ x - 1) • c by simp [sub_smul],
      norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hχbound.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχbound.1])
  · by_cases hxV : x ∈ V
    · have hxA : x ∈ A := Or.inr ⟨hxV, hxK⟩
      simp only [indicator_of_notMem hxT, indicator_of_mem hxA, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hχbound.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hχbound.2
    · have hz : χ x = 0 := notMem_support.mp (fun hx => hxV (hχV hx))
      simp [hz, hxT]

private theorem chartVolume_locallyFinite {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {ρ : Coordinates d → ℝ} (hρ : ContinuousOn ρ U) :
    IsLocallyFiniteMeasure (chartVolume U ρ) := by
  let : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : IsFiniteMeasureOnCompacts (borelVolume d) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Coordinates d)))
  let ν := (borelVolume d).comap (Subtype.val : U → Coordinates d)
  let : IsFiniteMeasureOnCompacts ν :=
    IsFiniteMeasureOnCompacts.comap' (borelVolume d) continuous_subtype_val
      (MeasurableEmbedding.subtype_coe hU.measurableSet)
  exact IsLocallyFiniteMeasure.withDensity_ofReal (μ := ν) (continuousOn_iff_continuous_domRestrict.mp hρ)

theorem weighted_chart_density : WeightedChartDensity := by
  intro d F _ _ U hU ρ hρ _ p _ hp f hf ε hε
  let := chartVolume_locallyFinite hU hρ.continuousOn
  let : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : SigmaCompactSpace U := inferInstance
  let P : (U → F) → Prop := fun k =>
    ∃ g : Coordinates d → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      k = fun x : U => g x
  suffices ∃ k : U → F, P k ∧ eLpNorm (f - k) p (chartVolume U ρ).completion < ε by
    obtain ⟨_, ⟨g, hg, hgc, hgU, rfl⟩, herr⟩ := this
    have hd : MemLp (f - fun x : U => g x) p (chartVolume U ρ).completion :=
      herr.trans_le le_top
    have hmem : MemLp (fun x : U => g x) p (chartVolume U ρ).completion := by
      simpa only [sub_sub_cancel] using hf.sub hd
    exact ⟨g, hg, hgc, hgU, hmem, herr⟩
  refine dense_of_cutoffs (chartVolume U ρ) (P := P) ?_ ?_ hp hf hε
  · rintro _ _ ⟨g, hg, hgc, hgU, rfl⟩ ⟨k, hk, hkc, hkU, rfl⟩
    exact ⟨g + k, hg.add hk, hgc.add hkc, (tsupport_add g k).trans (union_subset hgU hkU), rfl⟩
  · intro K V hK hV hKV c
    let C := Subtype.val '' K
    let O := Subtype.val '' V
    have hC : IsCompact C := hK.image continuous_subtype_val
    have hO : IsOpen O := hU.isOpenMap_subtype_val _ hV
    have hCO : C ⊆ O := image_mono hKV
    obtain ⟨L, hL, hCL, hLO⟩ := exists_compact_between hC hO hCO
    obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hC.isClosed hCL
    let k := fun x : Coordinates d => χ x • c
    have hkL : tsupport k ⊆ L := by
      refine closure_minimal (fun x hx => ?_) hL.isClosed
      have hxχ : x ∈ support χ := by
        contrapose hx
        simp [k, notMem_support.mp hx]
      exact interior_subset (hχsupp ▸ hxχ)
    refine ⟨fun x : U => χ x, hχ.continuous.comp continuous_subtype_val,
      (range_comp_subset_range Subtype.val χ).trans hχrange, ?_, ?_, k,
      hχ.smul contDiff_const, hL.of_isClosed_subset isClosed_closure hkL,
      hkL.trans (hLO.trans (fun _ ⟨y, _, hy⟩ => hy ▸ y.property)), rfl⟩
    · intro x hx
      have hxχ : (x : Coordinates d) ∈ support χ := hx
      obtain ⟨y, hy, heq⟩ := hLO (interior_subset (hχsupp ▸ hxχ))
      exact Subtype.coe_injective heq ▸ hy
    · intro x hx
      exact (hχone x).mp ⟨x, hx, rfl⟩

theorem manifold_density : ManifoldDensity := by
  intro d M F _ _ _ _ _ _ _ _ μ hμ p _ hp f hf ε hε
  obtain ⟨e, hcover, hcharts⟩ := hμ
  have hcl : (⋃ i, closure (e i).source) = univ :=
    eq_top_mono (iUnion_mono fun _ => subset_closure) hcover
  let : SigmaCompactSpace M := ⟨hcl ▸ isSigmaCompact_iUnion_of_isCompact
    (fun i => closure (e i).source) (fun i => (hcharts i).2.1)⟩
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (Coordinates d) M
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coordinates d) M
  let : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨i, hx⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
    obtain ⟨ρ, hρ, _, he⟩ := (hcharts i).2.2
    let ν := chartVolume (e i).target ρ
    let : IsLocallyFiniteMeasure ν := chartVolume_locallyFinite (e i).open_target hρ.continuousOn
    let E := (e i).toHomeomorphSourceTarget
    obtain ⟨V, hVx, hV, hVfin⟩ := ν.exists_isOpen_measure_lt_top (E ⟨x, hx⟩)
    let W := E ⁻¹' V
    have hW : IsOpen W := hV.preimage E.continuous
    refine ⟨Subtype.val '' W, ((e i).open_source.isOpenMap_subtype_val _ hW).mem_nhds
      ⟨⟨x, hx⟩, hVx, rfl⟩, ?_⟩
    calc
      μ (Subtype.val '' W) = (μ.comap Subtype.val) W :=
        (comap_subtype_coe_apply (e i).open_source.measurableSet μ W).symm
      _ = ν V := by
        change (μ.comap Subtype.val) (E ⁻¹' V) = chartVolume (e i).target ρ V
        rw [← he, Measure.map_apply E.continuous.measurable hV.measurableSet]
      _ < ⊤ := hVfin
  let P : (M → F) → Prop := fun g =>
    ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, F) ∞ g ∧ HasCompactSupport g
  suffices ∃ g : M → F, P g ∧ eLpNorm (f - g) p μ.completion < ε by
    obtain ⟨g, ⟨hs, hc⟩, h⟩ := this
    have hd : MemLp (f - g) p μ.completion := h.trans_le le_top
    have hmem : MemLp g p μ.completion := by simpa only [sub_sub_cancel] using hf.sub hd
    exact ⟨g, hs, hc, hmem, h⟩
  refine dense_of_cutoffs μ (P := P) (fun f g hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩)
    ?_ hp hf hε
  intro K V hK hV hKV c
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, Coordinates d)) (n := ⊤)
      isOpen_interior hK.isClosed hKL
  refine ⟨χ, hχ.continuous, hχrange, hχsupp ▸ interior_subset.trans hLV,
    fun x hx => (hχone x).mp hx, hχ.smul contMDiff_const, ?_⟩
  apply hL.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hL.isClosed
  intro x hx
  have hxχ : x ∈ support χ := by
    contrapose hx
    simp [notMem_support.mp hx]
  exact interior_subset (hχsupp ▸ hxχ)


open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

private theorem metricSquare_smul {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (G : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) (r : ℝ) :
    metricSquare G (r • v) = r ^ 2 * metricSquare G v := by
  have hstar : star (r • WithLp.ofLp v) = r • star (WithLp.ofLp v) := by
    ext i
    simp [RCLike.real_smul_eq_coe_mul, mul_comm]
  rw [metricSquare, WithLp.ofLp_smul, hstar, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, RCLike.smul_re, RCLike.smul_re, metricSquare]
  ring

theorem metric_bounds : MetricBounds := by
  intro d n 𝕜 _ K G hK hG hpos
  let S := K ×ˢ Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  let q := fun z : Coordinates d × EuclideanSpace 𝕜 (Fin n) => metricSquare (G z.1) z.2
  have hq : ContinuousOn q S := by
    have hG' : ContinuousOn (fun z : Coordinates d × EuclideanSpace 𝕜 (Fin n) => G z.1) S :=
      hG.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hv (i : Fin n) : Continuous (fun z : Coordinates d × EuclideanSpace 𝕜 (Fin n) =>
        WithLp.ofLp z.2 i) := (PiLp.continuous_apply 2 _ i).comp continuous_snd
    unfold q metricSquare
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Pi.star_apply]
    apply RCLike.continuous_re.comp_continuousOn
    apply continuousOn_finsetSum _ (fun i _ => ?_)
    refine (continuous_star.comp (hv i)).continuousOn.mul ?_
    apply continuousOn_finsetSum _ (fun j _ => ?_)
    exact ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hG')).mul (hv j).continuousOn
  have hqpos {z} (hz : z ∈ S) : 0 < q z := by
    have hv : z.2 ≠ 0 := by
      have hnorm : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
      exact fun h => by simp [h] at hnorm
    have hv' : WithLp.ofLp z.2 ≠ 0 := fun h => hv ((WithLp.ofLp_injective 2) (show WithLp.ofLp z.2 = WithLp.ofLp 0 from h))
    exact (RCLike.pos_iff.mp ((hpos z.1 hz.1).dotProduct_mulVec_pos hv')).1
  by_cases hne : S.Nonempty
  · obtain ⟨z₁, hz₁, hmin⟩ := hS.exists_isMinOn hne hq
    obtain ⟨z₂, hz₂, hmax⟩ := hS.exists_isMaxOn hne hq
    refine ⟨q z₁, q z₂, hqpos hz₁, hqpos hz₂, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · subst v
      simp [metricSquare]
    let u := ‖v‖⁻¹ • v
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    have hvu : ‖v‖ • u = v := by rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hval : metricSquare (G x) v = ‖v‖ ^ 2 * q (x, u) := by
      rw [← metricSquare_smul, hvu]
    rw [hval, mul_comm (q z₁), mul_comm (q z₂)]
    exact ⟨mul_le_mul_of_nonneg_left (hmin (show (x, u) ∈ S from ⟨hx, hu⟩)) (sq_nonneg _),
      mul_le_mul_of_nonneg_left (hmax (show (x, u) ∈ S from ⟨hx, hu⟩)) (sq_nonneg _)⟩
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x hx v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      apply hne
      refine ⟨(x, ‖v‖⁻¹ • v), hx, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    simp [hv, metricSquare]


private theorem eLpNorm_two_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂μ := by
  simpa [ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf)

theorem metric_test_density : MetricTestDensity := by
  intro d n 𝕜 _ Q U ρ G hQ _ hK hKU hρ hρpos hG hGpos f hf hfin ε hε
  unfold metricSquareIntegral at hfin ⊢
  let μ := (chartVolume Q ρ).completion
  have hQU : Q ⊆ U := subset_closure.trans hKU
  obtain ⟨a, b, ha, hb, hcomp⟩ :=
    metric_bounds hK (hG.continuousOn.mono hKU) (fun x hx => hGpos x (hKU hx))
  have hlow : ENNReal.ofReal a * eLpNorm f 2 μ ^ (2 : ℕ) ≤
      ∫⁻ x, ENNReal.ofReal (metricSquare (G (chartPoint x)) (f x)) ∂μ := by
    rw [eLpNorm_two_sq hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun x => ?_)
    rw [← ENNReal.ofReal_mul ha.le]
    have hx : chartPoint x ∈ closure Q := subset_closure (show Q from x).property
    exact ENNReal.ofReal_le_ofReal (hcomp _ hx (f x)).1
  have hfp : MemLp f 2 μ := by
    rw [memLp_iff]
    by_contra! h
    have htop : eLpNorm f 2 μ = ⊤ := top_le_iff.mp h
    have hzero : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    rw [htop, pow_two, ENNReal.top_mul_top, ENNReal.mul_top hzero] at hlow
    exact hfin.not_ge hlow
  let δ := min 1 (ε / ENNReal.ofReal b)
  have hδ : 0 < δ := lt_min zero_lt_one (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
  obtain ⟨g, hg, hgc, hgQ, _, herr⟩ :=
    weighted_chart_density hQ (hρ.mono hQU) (fun x hx => hρpos x (hQU hx))
      (p := 2) (by norm_num) (by norm_num) hfp hδ
  let gQ : NullMeasurableSpace Q (chartVolume Q ρ) → EuclideanSpace 𝕜 (Fin n) := fun x => g (chartPoint x)
  have hgQ₀ : StronglyMeasurable (fun x : Q => g x) :=
    (hg.continuous.comp continuous_subtype_val).stronglyMeasurable
  let m := NullMeasurableSpace.instMeasurableSpace (μ := chartVolume Q ρ)
  have hgQ' : StronglyMeasurable[m] gQ := hgQ₀.mono (fun _ hs => hs.nullMeasurableSet)
  have hd : AEStronglyMeasurable (f - gQ) μ := hf.sub hgQ'.aestronglyMeasurable
  change eLpNorm (f - gQ) 2 μ < δ at herr
  refine ⟨g, hg, hgc, hgQ, ?_⟩
  calc
    _ ≤ ENNReal.ofReal b * eLpNorm (f - gQ) 2 μ ^ (2 : ℕ) := by
      rw [eLpNorm_two_sq hd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono (fun x => ?_)
      rw [← ENNReal.ofReal_mul hb.le]
      have hx : chartPoint x ∈ closure Q := subset_closure (show Q from x).property
      exact ENNReal.ofReal_le_ofReal (hcomp _ hx (f x - gQ x)).2
    _ ≤ ENNReal.ofReal b * eLpNorm (f - gQ) 2 μ := by
      have hle : eLpNorm (f - gQ) 2 μ ≤ 1 := herr.le.trans (min_le_left _ _)
      exact mul_le_mul_right (by simpa only [pow_two, one_mul] using
        (mul_le_mul_left hle (eLpNorm (f - gQ) 2 μ))) _
    _ < ε := ENNReal.mul_lt_of_lt_div' (herr.trans_le (min_le_right _ _))


/-- The coefficientwise scalar extension of a real positive definite matrix is
positive definite, including when the test vector has complex entries. -/
theorem posDef_map_ofReal {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (A.map (RCLike.ofReal : ℝ → 𝕜)).PosDef := by
  let B := A.map (RCLike.ofReal : ℝ → 𝕜)
  have hB : B.IsHermitian := hA.isHermitian.map _ (fun r => by simp [RCLike.star_def])
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hB (fun {v} hv => ?_)
  rw [RCLike.pos_iff]
  have him : RCLike.im (star v ⬝ᵥ (B *ᵥ v)) = 0 := by
    have hs := congrArg RCLike.im (hB.star_dotProduct_mulVec_comm v v)
    rw [RCLike.star_def, RCLike.conj_im] at hs
    linarith
  refine ⟨?_, him⟩
  let a : Fin n → ℝ := fun i => RCLike.re (v i)
  let b : Fin n → ℝ := fun i => RCLike.im (v i)
  have hsum : RCLike.re (star v ⬝ᵥ (B *ᵥ v)) =
      a ⬝ᵥ (A *ᵥ a) + b ⬝ᵥ (A *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Pi.star_apply, B, Matrix.map_apply,
      RCLike.star_def, RCLike.mul_re, map_sum, RCLike.conj_re, RCLike.conj_im,
      RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, RCLike.im_ofReal_mul, a, b]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum]
  have hnonneg (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg u
  have hnonzero : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    apply RCLike.ext
    · simpa [a] using congrFun h.1 i
    · simpa [b] using congrFun h.2 i
  rcases hnonzero with ha | hb
  · exact add_pos_of_pos_of_nonneg (by simpa using hA.dotProduct_mulVec_pos ha) (hnonneg b)
  · exact add_pos_of_nonneg_of_pos (hnonneg a) (by simpa using hA.dotProduct_mulVec_pos hb)


theorem riemannian_test_density : RiemannianTestDensity := by
  intro d n 𝕜 _ Q U ρ G hQ hU hK hKU hρ hρpos hG hGpos f hf hfin ε hε
  have hsmooth : ContDiffOn ℝ ∞ (fun x => (G x).map (RCLike.ofReal : ℝ → 𝕜)) U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).contDiff.comp_contDiffOn
      ((contDiffOn_pi.mp ((contDiffOn_pi.mp hG) i)) j)
  exact metric_test_density hQ hU hK hKU hρ hρpos hsmooth
    (fun x hx => posDef_map_ofReal (hGpos x hx)) hf hfin hε

end OrdinaryV89.ApSmoothDensity
