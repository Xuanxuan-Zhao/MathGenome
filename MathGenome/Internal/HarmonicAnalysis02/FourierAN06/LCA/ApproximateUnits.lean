import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.FourierData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.ApproximateUnits
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.Algebra.Group.Pointwise

/-! Approximate identities and their Fourier transforms for regular Haar measure. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped CompactlySupported ComplexConjugate ENNReal Pointwise Topology

namespace FourierAN06.LCA.ApproximateUnits

universe u

open Specs.FourierAN06.LCA.ApproximateUnits (IdentityNeighborhoods NormalizedKernel)
open ExpandedFA.BanachAlgebra

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

abbrev translateLp : Specs.FourierAN06.LCA.ApproximateUnits.TranslateLpType.{u} :=
  Specs.FourierAN06.LCA.ApproximateUnits.translateLpValue

abbrev kernelAverage : Specs.FourierAN06.LCA.ApproximateUnits.KernelAverageType.{u} :=
  Specs.FourierAN06.LCA.ApproximateUnits.kernelAverageValue

omit [μ.Regular] in
theorem translateLp_ae {p : ℝ≥0∞} (y : G) (f : Lp ℂ p μ) :
    translateLp μ y f =ᵐ[μ] fun x => f (y⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ y⁻¹)

omit [μ.Regular] in
@[simp] theorem translateLp_one {p : ℝ≥0∞} (f : Lp ℂ p μ) :
    translateLp μ 1 f = f := by
  apply Lp.ext
  simpa using translateLp_ae μ 1 f

theorem continuous_translateLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    Continuous (fun y => translateLp μ y f) := by
  let shift (y : G) : C(G, G) := ⟨fun x => y⁻¹ * x, continuous_const.mul continuous_id⟩
  have hc : Continuous shift :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fst.inv.mul continuous_snd)
  exact continuous_const.compMeasurePreservingLp hc
    (fun y => measurePreserving_mul_left μ y⁻¹) hp

private theorem integrable_orbit {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (v : C_c(G, ℂ)) (f : Lp ℂ p μ) :
    Integrable (fun y => v y • translateLp μ y f) μ := by
  refine GroupAlgebraCharacters.integrable_smul_continuous_bounded μ
    (v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport) v.continuous.measurable
    (continuous_translateLp μ hp f) (C := ‖f‖) fun y => ?_
  exact (Lp.norm_compMeasurePreserving f (measurePreserving_mul_left μ y⁻¹)).le

omit [T2Space G] [μ.Regular] in
private theorem exists_normalizedKernel {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ v : C_c(G, ℂ), NormalizedKernel μ v ∧ tsupport v ⊆ V := by
  obtain ⟨U, hUV, hU, h1U⟩ := mem_nhds_iff.mp hV
  obtain ⟨g, hg1, hgc, hgs, hg⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (K := {(1 : G)}) isCompact_singleton hU (singleton_subset_iff.mpr h1U)
  have hgpos (x : G) : 0 ≤ g x := (hg x).1
  have hgone : g 1 = 1 := hg1 (by simp)
  let a := ∫ x, g x ∂μ
  have ha : 0 < a := g.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hgc hgpos (by rw [hgone]; exact one_ne_zero)
  have hgc' : HasCompactSupport g := hgc
  let v : C_c(G, ℂ) :=
    ⟨⟨fun x => ((g x / a : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (g.continuous.div_const a)⟩,
      hgc'.comp_left (g := fun r : ℝ => ((r / a : ℝ) : ℂ)) (by simp)⟩
  refine ⟨v, ⟨fun x => ⟨Complex.ofReal_im _, div_nonneg (hgpos x) ha.le⟩, ?_⟩, ?_⟩
  · change (∫ x, ((g x / a : ℝ) : ℂ) ∂μ) = 1
    rw [integral_complex_ofReal, integral_div, div_self ha.ne']
    norm_cast
  · exact (closure_mono (support_comp_subset (g := fun r : ℝ => ((r / a : ℝ) : ℂ))
      (by simp) g)).trans (hgs.trans hUV)

private def flipKernel (v : C_c(G, ℂ)) : C_c(G, ℂ) :=
  ⟨⟨involution v, Complex.continuous_conj.comp (v.continuous.comp continuous_inv)⟩,
    (v.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)).comp_left
      (g := conj) (by simp)⟩

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
@[simp] private theorem flipKernel_apply (v : C_c(G, ℂ)) (x : G) :
    flipKernel v x = conj (v x⁻¹) := rfl

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem tsupport_flipKernel (v : C_c(G, ℂ)) :
    tsupport (flipKernel v) = (tsupport v)⁻¹ := by
  have h : support (flipKernel v) = Inv.inv ⁻¹' support v := by
    ext x
    simp [mem_support]
  change closure (support (flipKernel v)) = Inv.inv ⁻¹' closure (support v)
  rw [h]
  exact ((Homeomorph.inv G).preimage_closure _).symm

omit [T2Space G] in
private theorem normalized_flipKernel (v : C_c(G, ℂ)) (hv : NormalizedKernel μ v) :
    NormalizedKernel μ (flipKernel v) := by
  refine ⟨fun x => ?_, ?_⟩
  · have h := hv.1 x⁻¹
    simp [h.1, h.2]
  · have h : (flipKernel v : G → ℂ) = fun x => v x⁻¹ := by
      funext x
      exact Complex.ext (by simp) (by simp [(hv.1 x⁻¹).1])
    rw [h, integral_inv_eq_self, hv.2]

omit [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
private theorem convolution_support (v w : C_c(G, ℂ)) :
    tsupport (convolutionIntegral μ v w) ⊆ tsupport v * tsupport w := by
  apply closure_minimal _ (v.hasCompactSupport.mul w.hasCompactSupport).isClosed
  intro x hx
  by_contra hn
  apply hx
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun y => by
    by_contra h
    obtain ⟨hv, hw⟩ := mul_ne_zero_iff.mp h
    apply hn
    exact ⟨y, subset_tsupport v hv, y⁻¹ * x, subset_tsupport w hw, by simp⟩

private def convolutionKernel (v w : C_c(G, ℂ)) : C_c(G, ℂ) where
  toContinuousMap := ⟨convolutionIntegral μ v w, by
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support (μ := μ)
      v.hasCompactSupport
      (((v.continuous.comp continuous_snd).mul
        (w.continuous.comp (continuous_snd.inv.mul continuous_fst))).continuousOn)
      (fun x y _ hy => by rw [show v y = 0 from image_eq_zero_of_notMem_tsupport hy, zero_mul])⟩
  hasCompactSupport' := IsCompact.of_isClosed_subset
    (v.hasCompactSupport.mul w.hasCompactSupport) isClosed_closure (convolution_support μ v w)

private def kernelL1 (v : C_c(G, ℂ)) : G →₁[μ] ℂ :=
  (v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).toL1 v

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
private theorem kernelL1_ae (v : C_c(G, ℂ)) : kernelL1 μ v =ᵐ[μ] v :=
  Integrable.coeFn_toL1 _

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
private theorem fourier_kernelL1 (v : C_c(G, ℂ)) (χ : PontryaginDual G) :
    GroupAlgebraCharacters.fourierValue μ χ (kernelL1 μ v) = fourierIntegral μ v χ :=
  congrFun (AN06.Groups.fourier_eq_of_ae_eq _ (kernelL1_ae μ v)) χ

private theorem fourier_convolutionKernel (v w : C_c(G, ℂ)) (χ : PontryaginDual G) :
    fourierIntegral μ (convolutionKernel μ v w) χ =
      fourierIntegral μ v χ * fourierIntegral μ w χ := by
  have h := GroupAlgebraCharacters.convolution_ae_of_continuous_compact μ v.continuous v.hasCompactSupport
    w.continuous w.hasCompactSupport
  change convolution μ (kernelL1 μ v) (kernelL1 μ w) =ᵐ[μ] convolutionKernel μ v w at h
  calc
    _ = GroupAlgebraCharacters.fourierValue μ χ (convolution μ (kernelL1 μ v) (kernelL1 μ w)) :=
      (congrFun (AN06.Groups.fourier_eq_of_ae_eq _ h) χ).symm
    _ = _ := (GroupAlgebraCharacters.fourier_convolution μ χ (kernelL1 μ v) (kernelL1 μ w)).trans
      (congrArg₂ (· * ·) (fourier_kernelL1 μ v χ) (fourier_kernelL1 μ w χ))

private theorem normalized_convolutionKernel (v w : C_c(G, ℂ))
    (hv : NormalizedKernel μ v) (hw : NormalizedKernel μ w) :
    NormalizedKernel μ (convolutionKernel μ v w) := by
  refine ⟨fun x => ?_, ?_⟩
  · change (∫ y, v y * w (y⁻¹ * x) ∂μ).im = 0 ∧
      0 ≤ (∫ y, v y * w (y⁻¹ * x) ∂μ).re
    have hi : Integrable (fun y => v y * w (y⁻¹ * x)) μ :=
      GroupAlgebraCharacters.integrable_convolution_of_continuous_compact μ
      v.continuous v.hasCompactSupport w.continuous w.hasCompactSupport x
    constructor
    · change RCLike.im (∫ y, v y * w (y⁻¹ * x) ∂μ) = 0
      rw [← integral_im hi]
      simp [fun y => (hv.1 y).1, fun y => (hw.1 y).1]
    · change 0 ≤ RCLike.re (∫ y, v y * w (y⁻¹ * x) ∂μ)
      rw [← integral_re hi]
      apply integral_nonneg
      intro y
      simpa [Complex.mul_re, (hv.1 y).1, (hw.1 (y⁻¹ * x)).1] using
        mul_nonneg (hv.1 y).2 (hw.1 (y⁻¹ * x)).2
  · have h := fourier_convolutionKernel μ v w (1 : PontryaginDual G)
    simpa [AN06.Groups.fourierIntegral, hv.2, hw.2] using h

private theorem norm_eq_re {z : ℂ} (hi : z.im = 0) (hr : 0 ≤ z.re) :
    ‖z‖ = z.re := by
  have h : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
  conv_lhs => rw [← h]
  exact Complex.norm_of_nonneg hr

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
private theorem integral_norm_normalized (v : C_c(G, ℂ)) (hv : NormalizedKernel μ v) :
    (∫ x, ‖v x‖ ∂μ) = 1 := by
  simp_rw [fun x => norm_eq_re (hv.1 x).1 (hv.1 x).2]
  change (∫ x, RCLike.re (v x) ∂μ) = 1
  have hi : Integrable (fun x => v x) μ :=
    v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport
  rw [integral_re hi, hv.2]
  rfl

omit [μ.Regular] in
private theorem norm_fourier_le (v : C_c(G, ℂ)) (hv : NormalizedKernel μ v) (χ : PontryaginDual G) :
    ‖fourierIntegral μ v χ‖ ≤ 1 := by
  rw [← fourier_kernelL1]
  refine (GroupAlgebraCharacters.fourier_norm_le μ χ (kernelL1 μ v)).trans_eq ?_
  rw [L1.norm_eq_integral_norm]
  exact (integral_congr_ae ((kernelL1_ae μ v).fun_comp norm)).trans
    (integral_norm_normalized μ v hv)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
private theorem norm_weighted_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (v : C_c(G, ℂ)) (hv : NormalizedKernel μ v) {F : G → E}
    (hi : Integrable (fun y => v y • F y) μ) (a : E) {δ : ℝ}
    (hδ : ∀ y ∈ tsupport v, ‖F y - a‖ ≤ δ) :
    ‖(∫ y, v y • F y ∂μ) - a‖ ≤ δ := by
  have hvi : Integrable (fun x => v x) μ :=
    v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport
  have hconst : (∫ y, v y • a ∂μ) = a := by
    rw [integral_smul_const, hv.2, one_smul]
  calc
    _ = ‖∫ y, v y • (F y - a) ∂μ‖ := by
      simp_rw [smul_sub]
      rw [integral_sub hi (hvi.smul_const a), hconst]
    _ ≤ ∫ y, ‖v y‖ * δ ∂μ := by
      apply norm_integral_le_of_norm_le (hvi.norm.mul_const δ)
      exact Eventually.of_forall fun y => by
        by_cases hy : y ∈ tsupport v
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hδ y hy) (norm_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hy]
    _ = δ := by rw [integral_mul_const, integral_norm_normalized μ v hv, one_mul]

/-- The reverse inclusion net of all identity neighborhoods has a nontrivial index filter. -/
theorem identityNeighborhoods_atBot_neBot (H : Type u) [One H] [TopologicalSpace H] :
    (atBot : Filter (IdentityNeighborhoods H)).NeBot := by
  let : Nonempty (IdentityNeighborhoods H) := ⟨⟨univ, univ_mem⟩⟩
  let : IsCodirectedOrder (IdentityNeighborhoods H) :=
    ⟨fun U V => ⟨⟨U.1 ∩ V.1, inter_mem U.2 V.2⟩, inter_subset_left, inter_subset_right⟩⟩
  exact atBot_neBot

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem eventually_subsets {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∀ᶠ V : IdentityNeighborhoods G in atBot, V.1 ⊆ U :=
  eventually_le_atBot (⟨U, hU⟩ : IdentityNeighborhoods G)

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem eventually_div_subsets {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∀ᶠ V : IdentityNeighborhoods G in atBot, V.1 * V.1⁻¹ ⊆ U := by
  obtain ⟨W, hW, _, hWs, hWU⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  filter_upwards [eventually_subsets hW] with V hV
  exact (Set.mul_subset_mul hV (Set.inv_subset_inv.mpr hV)).trans (by simpa only [hWs] using hWU)

private theorem kernelAverage_tendsto {ι : Type*} {l : Filter ι} (v : ι → C_c(G, ℂ))
    (hv : ∀ i, NormalizedKernel μ (v i))
    (hs : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, tsupport (v i) ⊆ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    Tendsto (fun i => kernelAverage μ (v i) f) l (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcont : Continuous (fun y => ‖translateLp μ y f - f‖) :=
    ((continuous_translateLp μ hp f).sub continuous_const).norm
  have hU : {y | ‖translateLp μ y f - f‖ < ε / 2} ∈ 𝓝 (1 : G) :=
    (isOpen_lt hcont continuous_const).mem_nhds (by simp [show 0 < ε / 2 by positivity])
  filter_upwards [hs _ hU] with i hi
  rw [dist_eq_norm]
  exact (norm_weighted_sub_le μ (v i) (hv i) (integrable_orbit μ hp (v i) f)
    f (fun y hy => (hi hy).le)).trans_lt (half_lt_self hε)

omit [IsTopologicalGroup G] [T2Space G] [μ.Regular] in
private theorem fourier_tendstoUniformlyOn {ι : Type*} {l : Filter ι} (v : ι → C_c(G, ℂ))
    (hv : ∀ i, NormalizedKernel μ (v i))
    (hs : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, tsupport (v i) ⊆ U)
    {K : Set (PontryaginDual G)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => fourierIntegral μ (v i)) 1 l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have heval : Continuous (fun z : G × PontryaginDual G => conj (z.2 z.1 : ℂ)) :=
    Complex.continuous_conj.comp (continuous_subtype_val.comp
      ((continuous_eval (F := G →ₜ* Circle)).comp continuous_swap))
  have hU : {y : G | ∀ χ ∈ K, ‖conj (χ y : ℂ) - 1‖ < ε / 2} ∈ 𝓝 (1 : G) := by
    apply hK.eventually_forall_of_forall_eventually
    intro χ _
    apply (isOpen_lt ((heval.sub continuous_const).norm) continuous_const).mem_nhds
    simp [show 0 < ε / 2 by positivity]
  filter_upwards [hs _ hU] with i hi χ hχ
  rw [dist_comm, dist_eq_norm]
  exact (norm_weighted_sub_le μ (v i) (hv i)
    (AN06.Groups.integrable_fourierIntegrand
      ((v i).continuous.integrable_of_hasCompactSupport (v i).hasCompactSupport) χ)
    (1 : ℂ) (fun y hy => (hi hy χ hχ).le)).trans_lt (half_lt_self hε)

theorem exists_approximateUnits : Specs.FourierAN06.LCA.ApproximateUnits.approximateUnitsProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _
  choose u hu hs using fun V : IdentityNeighborhoods G => exists_normalizedKernel μ V.2
  let w (V : IdentityNeighborhoods G) := flipKernel (u V)
  let k (V : IdentityNeighborhoods G) := convolutionKernel μ (u V) (w V)
  have hw V : NormalizedKernel μ (w V) := normalized_flipKernel μ (u V) (hu V)
  have hk V : NormalizedKernel μ (k V) := normalized_convolutionKernel μ (u V) (w V) (hu V) (hw V)
  have hws (V : IdentityNeighborhoods G) : tsupport (w V) ⊆ V.1⁻¹ := by
    change tsupport (flipKernel (u V)) ⊆ _
    rw [tsupport_flipKernel]
    exact Set.inv_subset_inv.mpr (hs V)
  have hks (V : IdentityNeighborhoods G) : tsupport (k V) ⊆ V.1 * V.1⁻¹ :=
    (convolution_support μ (u V) (w V)).trans (Set.mul_subset_mul (hs V) (hws V))
  have hu' {U : Set G} (hU : U ∈ 𝓝 (1 : G)) : ∀ᶠ V in atBot, tsupport (u V) ⊆ U :=
    (eventually_subsets hU).mono fun V hV => (hs V).trans hV
  have hw' {U : Set G} (hU : U ∈ 𝓝 (1 : G)) : ∀ᶠ V in atBot, tsupport (w V) ⊆ U := by
    filter_upwards [eventually_subsets (inv_mem_nhds_one G hU)] with V hV
    exact (hws V).trans (by simpa using Set.inv_subset_inv.mpr hV)
  have hk' {U : Set G} (hU : U ∈ 𝓝 (1 : G)) : ∀ᶠ V in atBot, tsupport (k V) ⊆ U :=
    (eventually_div_subsets hU).mono fun V hV => (hks V).trans hV
  refine ⟨u, k, fun V => ⟨hu V, hs V, hk V, hks V, rfl⟩, ?_, ?_, ?_⟩
  · intro p _ hp f
    exact ⟨kernelAverage_tendsto μ u hu (fun _ => hu') hp f,
      kernelAverage_tendsto μ k hk (fun _ => hk') hp f,
      kernelAverage_tendsto μ w hw (fun _ => hw') hp f⟩
  · exact fun V χ => ⟨norm_fourier_le μ (u V) (hu V) χ, norm_fourier_le μ (k V) (hk V) χ⟩
  · exact fun K hK => ⟨fourier_tendstoUniformlyOn μ u hu (fun _ => hu') hK,
      fourier_tendstoUniformlyOn μ k hk (fun _ => hk') hK⟩

omit [μ.Regular] in
/-- At exponent one the orbit integral is the existing group algebra multiplication. -/
theorem kernelAverage_one_eq_convolution (v : G → ℂ) (F f : Lp ℂ 1 μ)
    (hF : F =ᵐ[μ] v) : kernelAverage μ v f = convolution μ F f := by
  apply integral_congr_ae
  filter_upwards [hF] with y hy
  change v y • translateLp μ y f = F y • translate μ y f
  rw [hy]
  rfl

section Pointwise

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def toL1OfFiniteMeasure {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] (hp : p ≠ ∞) :
    Lp ℂ p ν →L[ℂ] Lp ℂ 1 ν := by
  let L (f : Lp ℂ p ν) := ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ p)).toLp f
  have hL (f : Lp ℂ p ν) : L f =ᵐ[ν] f := MemLp.coeFn_toLp _
  let c : ℝ≥0∞ := ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hpow : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    have h : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    simp only [ENNReal.toReal_one, div_one, sub_nonneg, one_div]
    exact inv_le_one_of_one_le₀ h
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top ν univ)
  refine LinearMap.mkContinuous
    { toFun := L
      map_add' := ?_
      map_smul' := ?_ } c.toReal ?_
  · intro f g
    apply Lp.ext
    filter_upwards [hL (f + g), hL f, hL g, Lp.coeFn_add f g, Lp.coeFn_add (L f) (L g)]
      with x hfg hf hg hadd hsum
    exact hfg.trans (hadd.trans (by rw [hsum, Pi.add_apply, Pi.add_apply, hf, hg]))
  · intro a f
    apply Lp.ext
    filter_upwards [hL (a • f), hL f, Lp.coeFn_smul a f, Lp.coeFn_smul a (L f)]
      with x haf hf hsmul hprod
    exact haf.trans (hsmul.trans (by rw [RingHom.id_apply, hprod, Pi.smul_apply, Pi.smul_apply, hf]))
  · intro f
    change ‖L f‖ ≤ c.toReal * ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hL f), mul_comm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hc)
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ Fact.out (Lp.aestronglyMeasurable f))

private theorem toL1OfFiniteMeasure_ae {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] (hp : p ≠ ∞)
    (f : Lp ℂ p ν) : toL1OfFiniteMeasure hp f =ᵐ[ν] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ p))

omit [μ.IsHaarMeasure] in
private theorem lpSupport_compacts (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    ∃ K : ℕ × ℕ → Set G, (∀ n, IsCompact (K n)) ∧
      ∀ᵐ x ∂μ, x ∉ ⋃ n, K n → f x = 0 := by
  have hf := Lp.finStronglyMeasurable f ((zero_lt_one.trans_le
    (Fact.out : 1 ≤ p)).ne') hp
  choose K hK hnull using fun n =>
    GroupAlgebraCharacters.finite_measure_compact_cover μ
      (hf.approx n).measurableSet_support (hf.fin_support_approx n).ne
  have hae (n : ℕ) : ∀ᵐ x ∂μ, x ∉ support (hf.approx n) \ ⋃ j, K n j := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using hnull n
  refine ⟨fun n => K n.1 n.2, fun n => hK n.1 n.2, ?_⟩
  filter_upwards [ae_all_iff.mpr hae] with x hx hout
  have hzero (n : ℕ) : hf.approx n x = 0 := by
    by_contra hn
    apply hx n
    refine ⟨hn, ?_⟩
    intro hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    exact hout (mem_iUnion.mpr ⟨(n, j), hj⟩)
  exact tendsto_nhds_unique (hf.tendsto_approx x) (by simp only [hzero, tendsto_const_nhds])

-- Test on a compact set K by truncating the input to (tsupport v)⁻¹ * K.
-- The two orbit integrals then agree in L¹ of the finite restricted measure.
private theorem kernelAverage_on_compact (hp : p ≠ ∞) (v : C_c(G, ℂ))
    (f : Lp ℂ p μ) {K : Set G} (hK : IsCompact K) :
    (∀ x ∈ K, Integrable (fun y => v y * f (y⁻¹ * x)) μ) ∧
      kernelAverage μ v f =ᵐ[μ.restrict K] convolutionIntegral μ v f := by
  let L := (tsupport v)⁻¹ * K
  have hLc : IsCompact L := v.hasCompactSupport.inv.mul hK
  have hshift (y x : G) (hy : y ∈ tsupport v) (hx : x ∈ K) : y⁻¹ * x ∈ L :=
    Set.mul_mem_mul (by simpa using hy) hx
  let : IsFiniteMeasure (μ.restrict L) := ⟨by simpa using hLc.measure_lt_top (μ := μ)⟩
  have hi : Integrable (L.indicator f) μ := by
    apply (integrable_indicator_iff hLc.measurableSet).mpr
    exact memLp_one_iff_integrable.mp (((Lp.memLp f).restrict L).mono_exponent Fact.out)
  let g := hi.toL1 (L.indicator f)
  have hg : g =ᵐ[μ] L.indicator f := hi.coeFn_toL1
  have hsections (x : G) (hx : x ∈ K) :
      (fun y => v y * g (y⁻¹ * x)) =ᵐ[μ] fun y => v y * f (y⁻¹ * x) := by
    have hs : MeasurePreserving (fun y : G => y⁻¹ * x) μ μ :=
      (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
    filter_upwards [hs.quasiMeasurePreserving.ae hg] with y hy
    by_cases h : y ∈ tsupport v
    · rw [hy, indicator_of_mem (hshift y x h hx)]
    · rw [show v y = 0 from image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul]
  obtain ⟨C, hC⟩ := v.continuous.bounded_above_of_compact_support v.hasCompactSupport
  refine ⟨fun x hx => ?_, ?_⟩
  · exact (GroupAlgebraCharacters.scalar_convolution_integrable_of_bounded_left μ
      v.continuous.aestronglyMeasurable hC (L1.integrable_coeFn g) x).congr (hsections x hx)
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  let R : Lp ℂ p μ →L[ℂ] Lp ℂ 1 (μ.restrict K) :=
    (toL1OfFiniteMeasure hp).comp (LpToLpRestrictCLM G ℂ ℂ μ p K)
  let S : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 (μ.restrict K) := LpToLpRestrictCLM G ℂ ℂ μ 1 K
  have hR (a : Lp ℂ p μ) : R a =ᵐ[μ.restrict K] a :=
    (toL1OfFiniteMeasure_ae hp _).trans (LpToLpRestrictCLM_coeFn ℂ K a)
  have hS (a : Lp ℂ 1 μ) : S a =ᵐ[μ.restrict K] a := LpToLpRestrictCLM_coeFn ℂ K a
  have heq (y : G) : R (v y • translateLp μ y f) = S (v y • translateLp μ y g) := by
    by_cases hy : y ∈ tsupport v
    · have hgf := (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hg
      have ht : translateLp μ y f =ᵐ[μ.restrict K] translateLp μ y g := by
        filter_upwards [ae_restrict_mem hK.measurableSet,
          ae_restrict_of_ae (translateLp_ae μ y f), ae_restrict_of_ae (translateLp_ae μ y g),
          ae_restrict_of_ae hgf] with x hx hf' hg' hgf'
        rw [hf', hg', hgf', indicator_of_mem (hshift y x hy hx)]
      rw [map_smul, map_smul]
      exact congrArg (v y • ·) (Lp.ext ((hR _).trans (ht.trans (hS _).symm)))
    · rw [show v y = 0 from image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul,
        map_zero, map_zero]
  have hab : R (kernelAverage μ v f) = S (kernelAverage μ v g) := by
    calc
      R (kernelAverage μ v f) = ∫ y, R (v y • translateLp μ y f) ∂μ :=
        (R.integral_comp_comm (integrable_orbit μ hp v f)).symm
      _ = ∫ y, S (v y • translateLp μ y g) ∂μ := integral_congr_ae (.of_forall heq)
      _ = S (kernelAverage μ v g) := S.integral_comp_comm (integrable_orbit μ ENNReal.one_ne_top v g)
  have heq' : kernelAverage μ v f =ᵐ[μ.restrict K] kernelAverage μ v g :=
    (hR _).symm.trans (hab ▸ hS _)
  refine heq'.trans ?_
  rw [kernelAverage_one_eq_convolution μ v (kernelL1 μ v) g (kernelL1_ae μ v)]
  have hbridge := GroupAlgebraCharacters.convolution_ae_of_compact_left_rep μ
    v.continuous v.hasCompactSupport (kernelL1 μ v) g (kernelL1_ae μ v)
  filter_upwards [ae_restrict_of_ae hbridge, ae_restrict_mem hK.measurableSet] with x hx hxK
  exact hx.trans (integral_congr_ae (hsections x hxK))

/-- For a compact continuous kernel the scalar convolution integral exists at every point. -/
theorem integrable_convolution_section (hp : p ≠ ∞) (v : C_c(G, ℂ))
    (f : Lp ℂ p μ) (x : G) : Integrable (fun y => v y * f (y⁻¹ * x)) μ :=
  (kernelAverage_on_compact μ hp v f (K := {x}) isCompact_singleton).1 x (by simp)

omit [T2Space G] [Fact (1 ≤ p)] in
private theorem convolutionIntegral_off_support (v : C_c(G, ℂ)) (f : Lp ℂ p μ)
    {K : ℕ × ℕ → Set G} (hf : ∀ᵐ x ∂μ, x ∉ ⋃ n, K n → f x = 0)
    {x : G} (hx : x ∉ ⋃ n, tsupport v * K n) : convolutionIntegral μ v f x = 0 := by
  apply integral_eq_zero_of_ae
  have hs : MeasurePreserving (fun y : G => y⁻¹ * x) μ μ :=
    (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
  filter_upwards [hs.quasiMeasurePreserving.ae hf] with y hy
  change v y * f (y⁻¹ * x) = 0
  by_cases hv : y ∈ tsupport v
  · have hz : y⁻¹ * x ∉ ⋃ n, K n := by
      intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      apply hx
      exact mem_iUnion.mpr ⟨n, y, hv, y⁻¹ * x, hn, by simp⟩
    rw [hy hz, mul_zero]
  · rw [show v y = 0 from image_eq_zero_of_notMem_tsupport hv, zero_mul]

/-- Compact scalar kernels act by their pointwise convolution formula on every finite Lᵖ. -/
theorem kernelAverage_ae : Specs.FourierAN06.LCA.ApproximateUnits.kernelAverageProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ p _ hp v f
  refine ⟨integrable_orbit μ hp v f, .of_forall (integrable_convolution_section μ hp v f), ?_⟩
  -- Local equality extends to the countable compact support of the two functions.
  -- Off the union, the scalar integral vanishes by the support of the input.
  obtain ⟨K, hK, hf⟩ := lpSupport_compacts μ hp f
  obtain ⟨J, hJ, ha⟩ := lpSupport_compacts μ hp (kernelAverage μ v f)
  let M (n : ℕ × ℕ) := J n ∪ tsupport v * K n
  have hM (n : ℕ × ℕ) : IsCompact (M n) := (hJ n).union (v.hasCompactSupport.mul (hK n))
  have hloc (n : ℕ × ℕ) :
      ∀ᵐ x ∂μ, x ∈ M n → kernelAverage μ v f x = convolutionIntegral μ v f x :=
    (ae_restrict_iff' (hM n).measurableSet).mp
      (kernelAverage_on_compact μ hp v f (hM n)).2
  filter_upwards [ae_all_iff.mpr hloc, ha] with x hx hxzero
  by_cases hxM : x ∈ ⋃ n, M n
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hxM
    exact hx n hn
  · have hxJ : x ∉ ⋃ n, J n := fun h => hxM (iUnion_mono (fun _ => subset_union_left) h)
    have hxK : x ∉ ⋃ n, tsupport v * K n :=
      fun h => hxM (iUnion_mono (fun _ => subset_union_right) h)
    exact (hxzero hxJ).trans (convolutionIntegral_off_support μ v f hf hxK).symm

/-- The pointwise convolution of compact continuous representatives represents their
orbit integral in every finite Lᵖ. -/
theorem kernelAverage_compact_ae (hp : p ≠ ∞) (v w : C_c(G, ℂ)) :
    kernelAverage μ v
      ((w.continuous.memLp_of_hasCompactSupport w.hasCompactSupport).toLp w : Lp ℂ p μ)
      =ᵐ[μ] convolutionIntegral μ v w := by
  let hw : MemLp (fun x => w x) p μ := w.continuous.memLp_of_hasCompactSupport w.hasCompactSupport
  let W := hw.toLp (fun x => w x)
  refine (kernelAverage_ae μ hp v W).2.2.trans (.of_forall fun x => ?_)
  have hs : MeasurePreserving (fun y : G => y⁻¹ * x) μ μ :=
    (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
  apply integral_congr_ae
  filter_upwards [hs.quasiMeasurePreserving.ae hw.coeFn_toLp] with y hy
  change v y * W (y⁻¹ * x) = v y * w (y⁻¹ * x)
  rw [hy]

end Pointwise

end FourierAN06.LCA.ApproximateUnits
