import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_13
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Multiplication
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.BasisTrace
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_11
noncomputable section
open MeasureTheory ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Models.CoordinateMultiplicationModel
namespace FourVolumeAnalysis.AN09
open BoundStateSpec WaveSpec SymmetricSpec

private theorem alpha_data : 1 < α ∧ Real.log (α / (α - 1)) = 1 := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have ha : 1 < α := (one_lt_div (sub_pos.mpr he)).mpr (by linarith)
  refine ⟨ha, ?_⟩
  have e : α / (α - 1) = Real.exp 1 := by
    apply (div_eq_iff (sub_pos.mpr ha).ne').mpr
    unfold α
    field_simp [show Real.exp 1 - 1 ≠ 0 by linarith]
    ring
  rw [e, Real.log_exp]

private instance : IsFiniteMeasure μ := by
  unfold μ
  infer_instance

private theorem interval_ae : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

private theorem bound_vectors (ha : 1 < α) :
    ∃ u g : H, (⇑u =ᵐ[μ] fun _ => (1 : ℂ)) ∧
    (⇑g =ᵐ[μ] fun x => ((α : ℂ) - x)⁻¹) ∧
    inner ℂ u g = (Real.log (α / (α - 1)) : ℂ) := by
  let f : ℝ → ℂ := fun x => ((α : ℂ) - x)⁻¹
  have hf : MemLp f 2 μ := by
    refine MemLp.of_bound (by unfold f; fun_prop) (α - 1)⁻¹ ?_
    filter_upwards [interval_ae] with x hx
    simp only [f, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr ha)
      ((sub_le_sub_left hx.2.le α).trans (le_abs_self _))
  have ho := memLp_const (μ := μ) (p := 2) (1 : ℂ)
  let u := ho.toLp _
  let g := hf.toLp _
  have hu := ho.coeFn_toLp
  have hg := hf.coeFn_toLp
  refine ⟨u, g, hu, hg, ?_⟩
  calc
    inner ℂ u g = ∫ x, (((α - x)⁻¹ : ℝ) : ℂ) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu, hg] with x hx hy
      change u x = 1 at hx
      change g x = f x at hy
      simp [hx, hy, f, RCLike.inner_apply]
    _ = _ := by
      rw [integral_complex_ofReal, μ, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹), sub_zero,
        integral_inv_of_pos (sub_pos.mpr ha) (zero_lt_one.trans ha)]

private theorem rank_trace (u : H) : Specs.MemSchattenValue 1 (perturbation u) := by
  refine memSchatten_finiteRank _ _ ?_ le_rfl
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {u})
  rintro _ ⟨x, rfl⟩
  exact Submodule.smul_mem _ (inner ℂ u x) (Submodule.subset_span (Set.mem_singleton u))

private theorem bounded_sa (T : H →L[ℂ] H) :
    selfAdjoint (T.toPMap ⊤) ↔ _root_.IsSelfAdjoint T := by
  have hd : Dense ((⊤ : Submodule ℂ H) : Set H) := by simp
  change (Dense ((⊤ : Submodule ℂ H) : Set H) ∧
    T.toPMap ⊤ = (T.toPMap ⊤).adjoint) ↔ star T = T
  rw [and_iff_right hd, T.toPMap_adjoint_eq_adjoint_toPMap_of_dense hd,
    ContinuousLinearMap.star_eq_adjoint]
  constructor
  · intro e
    apply ContinuousLinearMap.ext
    intro x
    have hh := congrArg (fun A : Operator ℂ H H => A.graph) e
    have hm : (x, T x) ∈ (T.toPMap ⊤).graph :=
      (LinearPMap.mem_graph_iff _).mpr ⟨⟨x, Submodule.mem_top⟩, rfl, rfl⟩
    rw [hh, LinearPMap.mem_graph_iff] at hm
    obtain ⟨y, hy, he⟩ := hm
    change (y : H) = x at hy
    exact (congrArg T.adjoint hy.symm).trans he
  · intro e
    rw [e]

private abbrev E : ProjectionValuedMeasure ℝ H := coordinatePVM μ

private theorem coord_zero (B : Set ℝ) (hb : MeasurableSet B) (hz : μ B = 0) :
    E B = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [multiplicationIndicatorAction μ B hb x, ae_iff.mpr
    (show μ {r | ¬ r ∉ B} = 0 by simpa using hz), Lp.coeFn_zero ℂ 2 μ] with r hr hn h0
  exact hr.trans ((Set.indicator_of_notMem hn _).trans h0.symm)

private theorem coord_bounded : ∃ T : H →L[ℂ] H, pvmIntegral E Complex.ofReal = T.toPMap ⊤ := by
  let B := Set.Ioo (0 : ℝ) 1
  have hb : MeasurableSet B := measurableSet_Ioo
  let f := B.indicator Complex.ofReal
  have hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f := by
    refine ⟨Complex.measurable_ofReal.indicator hb, 1, fun x => ?_⟩
    by_cases hx : x ∈ B
    · simpa [f, hx, abs_of_pos hx.1] using hx.2.le
    · simp [f, hx]
  refine ⟨E.spectralIntegral f, Eq.trans ?_ (pvmIntegral_bounded E f hf)⟩
  apply pvmIntegral_congr E _ _ Complex.measurable_ofReal hf.1
  refine ⟨Bᶜ, hb.compl, coord_zero _ hb.compl ?_, fun x hx =>
    (Set.indicator_of_mem (not_not.mp hx) _).symm⟩
  change volume.restrict B Bᶜ = 0
  rw [Measure.restrict_apply hb.compl, Set.compl_inter_self, measure_empty]

private theorem coord_sa (T : H →L[ℂ] H) (ht : pvmIntegral E Complex.ofReal = T.toPMap ⊤) :
    selfAdjoint (T.toPMap ⊤) := by
  rw [← ht]
  have h := truncationLaws E Complex.ofReal Complex.measurable_ofReal
  refine ⟨h.2.1, Eq.trans ?_ h.2.2.2.1.symm⟩
  have he : star Complex.ofReal = Complex.ofReal := by ext x; simp
  rw [he]

private theorem coord_ac (T : H →L[ℂ] H) (ht : pvmIntegral E Complex.ofReal = T.toPMap ⊤)
    (h : selfAdjoint (T.toPMap ⊤)) : acSpaceValue _ h = ⊤ := by
  let F := realResolution _ h
  let G := pvmImage F Complex.ofReal Complex.measurable_ofReal
  let G₀ := pvmImage E Complex.ofReal Complex.measurable_ofReal
  have hi : pvmIntegral G id = T.toPMap ⊤ :=
    ((pvmImageLaws F Complex.ofReal Complex.measurable_ofReal).2.2.1 id
      measurable_id).1.trans (realResolution_integral _ h)
  have hi₀ : pvmIntegral G₀ id = T.toPMap ⊤ :=
    ((pvmImageLaws E Complex.ofReal Complex.measurable_ofReal).2.2.1 id
      measurable_id).1.trans ht
  have hn : normal (T.toPMap ⊤) := hi ▸ (coordinateIntegralNormal G).1
  have hu := (normalSpectralRepresentation _ hn).2.2.1
  apply eq_top_iff.mpr
  intro x _
  unfold acSpaceValue
  rw [Submodule.mem_iInf]
  intro N
  let B := Complex.re ⁻¹' N.val
  have hb : MeasurableSet B := Complex.measurable_re N.property.1
  have he : F N.val = E N.val := (hu G hi B hb).symm.trans (hu G₀ hi₀ B hb)
  change F N.val x = 0
  rw [he, coord_zero _ N.property.1 (le_trans (Measure.restrict_le_self (s := Set.Ioo 0 1) N.val) N.property.2.le |>.antisymm
    (by simp))]
  rfl

private theorem eigen_orthogonal (T : H →L[ℂ] H) (h : selfAdjoint (T.toPMap ⊤))
    (g : H) (hg : T g = (α : ℂ) • g) (y : H) (hy : y ∈ acSpaceValue _ h) :
    inner ℂ g y = 0 := by
  let F := realResolution _ h
  let G := pvmImage F Complex.ofReal Complex.measurable_ofReal
  have hi : pvmIntegral G id = T.toPMap ⊤ :=
    ((pvmImageLaws F Complex.ofReal Complex.measurable_ofReal).2.2.1 id
      measurable_id).1.trans (realResolution_integral _ h)
  have hr := pvmIntegral_eigenspace G id measurable_id (α : ℂ)
  rw [hi] at hr
  have hm : g ∈ Set.range (G {z | id z = (α : ℂ)}) := by
    rw [← hr]
    exact ⟨Submodule.mem_top, hg⟩
  have he : G {z | id z = (α : ℂ)} = F {α} := by
    change F {x : ℝ | (x : ℂ) = (α : ℂ)} = _
    simp
  rw [he] at hm
  obtain ⟨v, hv⟩ := hm
  unfold acSpaceValue at hy
  rw [Submodule.mem_iInf] at hy
  have hz : F {α} y = 0 := hy ⟨{α}, measurableSet_singleton α, measure_singleton α⟩
  have hs : (F {α}).adjoint = F {α} := F.selfAdjoint _ (measurableSet_singleton α)
  rw [← hv, ← hs, ContinuousLinearMap.adjoint_inner_left, hz, inner_zero_right]

private theorem coord_action (T : H →L[ℂ] H) (ht : pvmIntegral E Complex.ofReal = T.toPMap ⊤)
    (f : H) : ⇑(T f) =ᵐ[μ] fun x => (x : ℂ) * f x := by
  have h := (multiplicationIntegralAction μ _ Complex.measurable_ofReal).2
  change ∀ x : (pvmIntegral E Complex.ofReal).domain,
    ⇑(pvmIntegral E Complex.ofReal x) =ᵐ[μ] fun r => (r : ℂ) * x.val r at h
  rw [ht] at h
  exact h ⟨f, Submodule.mem_top⟩

private theorem eigen_eq (T : H →L[ℂ] H) (ht : pvmIntegral E Complex.ofReal = T.toPMap ⊤)
    (u g : H) (hu : ⇑u =ᵐ[μ] fun _ => (1 : ℂ))
    (hg : ⇑g =ᵐ[μ] fun x => ((α : ℂ) - x)⁻¹) (hi : inner ℂ u g = 1) :
    (T + perturbation u) g = (α : ℂ) • g := by
  change T g + inner ℂ u g • u = _
  rw [hi, one_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (T g) u, Lp.coeFn_smul (α : ℂ) g, coord_action T ht g,
    hu, hg, interval_ae] with x hsum hsm hT h1 h2 hx
  have hn : (α : ℂ) - x ≠ 0 :=
    sub_ne_zero.mpr (mt (fun e => Complex.ofReal_injective e) (hx.2.trans alpha_data.1).ne')
  rw [hsum, hsm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hT, h1, h2]
  field_simp
  ring

theorem rankOneBoundState_conditional
    (kr : KatoRosenblumSpec.statement.{0}) : BoundStateSpec.statement := by
  obtain ⟨ha, hl⟩ := alpha_data
  obtain ⟨u, g, hu, hg, hi⟩ := bound_vectors ha
  obtain ⟨T, ht⟩ := coord_bounded
  have hi' : inner ℂ u g = 1 := by rw [hi, hl, Complex.ofReal_one]
  have hne : g ≠ 0 := fun hz => by simp [hz] at hi'
  have hr : _root_.IsSelfAdjoint (perturbation u) :=
    InnerProductSpace.adjoint_rankOne (𝕜 := ℂ) u u
  have he := eigen_eq T ht u g hu hg hi'
  have h₀ := coord_sa T ht
  have h : selfAdjoint ((T + perturbation u).toPMap ⊤) := by
    apply (bounded_sa _).mpr
    change ContinuousLinearMap.adjoint (T + perturbation u) = _
    rw [map_add]
    exact congrArg₂ (· + ·) ((bounded_sa T).mp h₀) hr
  have hac := coord_ac T ht h₀
  refine ⟨ha, T, u, g, coord_action T ht, hu, hg, hne, hi, hl, hr, rank_trace u, he,
    h₀, h, hac, ?_⟩
  intro plus
  have hd : ∀ (x : (T.toPMap ⊤).domain) (y : ((T + perturbation u).toPMap ⊤).domain),
      (x : H) = y → (T + perturbation u).toPMap ⊤ y - T.toPMap ⊤ x = perturbation u x := by
    intro x y e
    change T (y : H) + perturbation u (y : H) - T (x : H) = _
    rw [← e, add_sub_cancel_left]
  obtain ⟨W, hw, hc, U, huW, _⟩ := kr _ _ h₀ h rfl _ (rank_trace u) hd plus
  refine ⟨W, hw, hc, ?_, ?_⟩
  · intro x
    let v : acSpaceValue _ h₀ := ⟨x, by rw [hac]; exact Submodule.mem_top⟩
    exact (congrArg norm (huW v).symm).trans (U.norm_map v)
  · intro x
    apply eigen_orthogonal _ h g he
    change W x ∈ (acSpaceValue _ h : Set H)
    rw [← show Set.range W = (acSpaceValue _ h : Set H) from hc]
    exact ⟨x, rfl⟩

end FourVolumeAnalysis.AN09

theorem _root_.«FourVolumeAnalysis».«AN09».«rankOneBoundState» : _root_.«FourVolumeAnalysis».«AN09».«BoundStateSpec».«statement» :=
  @_root_.«FourVolumeAnalysis».«AN09».«rankOneBoundState_conditional» (@_root_.«FourVolumeAnalysis».«AN09».«katoRosenblum».{0})
