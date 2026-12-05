import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.GroupAlgebra
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.CharacterTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Fourier evaluation identifies the Pontryagin dual with the weak-* character space. -/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Uniformity

namespace FourierAN06.LCA

open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1 fourierLinear
  fourierLinear_nonzero norm_fourierLinear convolutionRing exists_compact_continuous_approximation)

universe u v

theorem pontryagin_dual_topology {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    LocallyCompactSpace (PontryaginDual G) ∧ T2Space (PontryaginDual G) ∧
      IsTopologicalGroup (PontryaginDual G) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem tendsto_pontryagin_dual_iff {G : Type u} [CommGroup G] [TopologicalSpace G]
    {ι : Type v} {l : Filter ι} {χ : ι → PontryaginDual G} {χ₀ : PontryaginDual G} :
    Tendsto χ l (𝓝 χ₀) ↔
      ∀ K : Set G, IsCompact K → TendstoUniformlyOn (fun i x => χ i x) (fun x => χ₀ x) l K := by
  let F : PontryaginDual G → C(G, Circle) := ContinuousMonoidHom.toContinuousMap
  have hF : IsInducing F := ContinuousMonoidHom.isInducing_toContinuousMap G Circle
  rw [hF.tendsto_nhds_iff]
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn

section FourierContinuity

variable {G : Type u} [CommGroup G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
private theorem integrable_fourier_integrand {f : G → ℂ} (hf : Integrable f μ)
    (χ : PontryaginDual G) :
    Integrable (fun x => f x * conj (χ x : ℂ)) μ := by
  apply hf.mul_bdd (c := 1)
    ((continuous_subtype_val.comp (map_continuous χ)).star.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    change ‖conj (χ x : ℂ)‖ ≤ 1
    rw [Complex.norm_conj, Circle.norm_coe]

private theorem dist_fourierIntegral_le {f g : G → ℂ} (hf : Integrable f μ)
    (hg : Integrable g μ) (χ : PontryaginDual G) :
    dist (fourierIntegral μ f χ) (fourierIntegral μ g χ) ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  rw [dist_eq_norm]
  change ‖(∫ x, f x * conj (χ x : ℂ) ∂μ) - (∫ x, g x * conj (χ x : ℂ) ∂μ)‖ ≤ _
  rw [← integral_sub (integrable_fourier_integrand μ hf χ)
    (integrable_fourier_integrand μ hg χ)]
  calc
    _ ≤ ∫ x, ‖f x * conj (χ x : ℂ) - g x * conj (χ x : ℂ)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = _ := by simp only [← sub_mul, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]

variable [LocallyCompactSpace G]

private theorem continuous_fourierIntegral_of_hasCompactSupport [IsFiniteMeasureOnCompacts μ]
    {g : G → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Continuous (fourierIntegral μ g) := by
  let F : PontryaginDual G → G → ℂ := fun χ x => g x * conj (χ x : ℂ)
  have hEval : Continuous (fun p : PontryaginDual G × G => (p.1 p.2 : ℂ)) :=
    continuous_subtype_val.comp
      (show Continuous (fun p : (G →ₜ* Circle) × G => p.1 p.2) from continuous_eval)
  have hF : Continuous (Function.uncurry F) := (hg.comp continuous_snd).mul hEval.star
  exact continuousOn_univ.mp <|
    continuousOn_integral_of_compact_support (μ := μ) hgc hF.continuousOn
      (fun χ x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx])

/-- Compactly supported continuous approximants give continuity of the Fourier
integral in the compact-open topology for any integrable input. -/
theorem continuous_fourierIntegral [T2Space G] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) : Continuous (fourierIntegral μ f) := by
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨g, hgc, hfg, hg, hgLp⟩ := exists_compact_continuous_approximation
    ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hf)
    (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
  have hgi := memLp_one_iff_integrable.mp hgLp
  have hfg' : (∫ x, ‖f x - g x‖ ∂μ) ≤ ε / 2 := by
    change (∫ x, ‖(f - g) x‖ ∂μ) ≤ ε / 2
    rw [integral_norm_eq_lintegral_enorm (hf.sub hgi).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm (hf.sub hgi).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  refine ⟨fourierIntegral μ g, continuous_fourierIntegral_of_hasCompactSupport μ hg hgc, ?_⟩
  exact fun χ => hU (((dist_fourierIntegral_le μ hf hgi χ).trans hfg').trans_lt (half_lt_self hε))

end FourierContinuity

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G)

/-- The convolution characters with their inherited weak-* topology. -/
abbrev convolutionCharacterSet [μ.IsMulLeftInvariant] : Set (WeakDual ℂ (L1 μ)) :=
  Specs.FourierAN06.LCA.convolutionCharacterSetValue μ

abbrev ConvolutionCharacter [μ.IsMulLeftInvariant] := ↥(convolutionCharacterSet μ)

variable [μ.IsHaarMeasure] [μ.Regular]

private def fourierAsCharacter (χ : PontryaginDual G) : ConvolutionCharacter μ :=
  ⟨StrongDual.toWeakDual (fourierLinear μ χ), by
    refine ⟨?_, fourier_convolution μ χ⟩
    intro h
    exact fourierLinear_nonzero μ χ
      (congrArg ContinuousLinearMap.toLinearMap
        (show fourierLinear μ χ = (0 : L1 μ →L[ℂ] ℂ) from h))⟩

private theorem fourierAsCharacter_apply (χ : PontryaginDual G) (f : L1 μ) :
    (fourierAsCharacter μ χ).val f = fourier μ f χ :=
  rfl

private theorem bijective_fourierAsCharacter : Function.Bijective (fourierAsCharacter μ) := by
  have hclass (Λ : ConvolutionCharacter μ) :
      ∃! χ : PontryaginDual G, ∀ f, Λ.val f = fourier μ f χ := by
    let L := Λ.val.toStrongDual
    refine (character_classification μ L.toLinearMap ?_ Λ.prop.2).1
    intro h
    apply Λ.prop.1
    exact ContinuousLinearMap.ext fun f => LinearMap.congr_fun h f
  constructor
  · intro χ ψ h
    obtain ⟨η, _, hη⟩ := hclass (fourierAsCharacter μ χ)
    exact (hη χ (fourierAsCharacter_apply μ χ)).trans
      (hη ψ (fun f => by rw [h]; exact fourierAsCharacter_apply μ ψ f)).symm
  · intro Λ
    obtain ⟨χ, hχ, _⟩ := hclass Λ
    refine ⟨χ, Subtype.ext (ContinuousLinearMap.ext ?_)⟩
    exact fun f => (hχ f).symm

theorem norm_convolutionCharacter (Λ : ConvolutionCharacter μ) :
    ‖Λ.val.toStrongDual‖ = 1 := by
  obtain ⟨χ, rfl⟩ := (bijective_fourierAsCharacter μ).surjective Λ
  exact norm_fourierLinear μ χ

/-- Adjoining zero gives a compact Hausdorff subset of the weak dual. -/
theorem convolution_characters_with_zero :
    IsCompact (insert 0 (convolutionCharacterSet μ)) ∧
      T2Space ↥(insert 0 (convolutionCharacterSet μ)) := by
  let : NonUnitalNormedRing (L1 μ) := convolutionRing μ
  have hclosed : IsClosed (insert 0 (convolutionCharacterSet μ)) := by
    rw [Set.insert_eq, Set.union_comm]
    exact WeakDual.CharacterSpace.union_zero_isClosed ℂ (L1 μ)
  refine ⟨(WeakDual.isCompact_closedBall (0 : StrongDual ℂ (L1 μ)) 1).of_isClosed_subset
    hclosed ?_, inferInstance⟩
  intro Λ hΛ
  rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  rcases mem_insert_iff.mp hΛ with rfl | hΛ
  · simp
  · exact (norm_convolutionCharacter μ ⟨Λ, hΛ⟩).le

private theorem continuous_fourierAsCharacter : Continuous (fourierAsCharacter μ) := by
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro f
  exact continuous_fourierIntegral μ (MeasureTheory.L1.integrable_coeFn f)

-- Norm one supplies a common Lipschitz bound in the L¹ variable.
private theorem continuous_character_apply :
    Continuous (fun p : ConvolutionCharacter μ × L1 μ => p.1.val p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro Λ
    have hnorm : ‖Λ.val.toStrongDual‖ ≤ (1 : ℝ≥0) := by
      simpa only [NNReal.coe_one] using (norm_convolutionCharacter μ Λ).le
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le hnorm
  · intro f
    exact (WeakDual.eval_continuous f).comp continuous_subtype_val

private theorem continuous_inverse_character
    (e : PontryaginDual G ≃ ConvolutionCharacter μ)
    (he : ∀ χ, e χ = fourierAsCharacter μ χ) : Continuous e.symm := by
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  apply continuous_induced_rng.mpr
  rw [continuous_iff_continuousAt]
  intro p
  -- The translation ratio determines the inverse character near each functional.
  obtain ⟨f, hf⟩ : ∃ f : L1 μ, p.1.val f ≠ 0 := by
    by_contra! hz
    exact p.1.prop.1 (ContinuousLinearMap.ext hz)
  have hdenom : Continuous (fun q : ConvolutionCharacter μ × G => q.1.val f) :=
    (WeakDual.eval_continuous f).comp (continuous_subtype_val.comp continuous_fst)
  have hnum : Continuous (fun q : ConvolutionCharacter μ × G => q.1.val (translate μ q.2 f)) :=
    (continuous_character_apply μ).comp
      (continuous_fst.prodMk ((translation_continuity μ f).2.comp continuous_snd))
  have hratio := (hnum.continuousAt.div hdenom.continuousAt hf).star
  have hne : ∀ᶠ q in 𝓝 p, q.1.val f ≠ 0 :=
    hdenom.continuousAt.eventually_ne hf
  have hformula (q : ConvolutionCharacter μ × G) (hq : q.1.val f ≠ 0) :
      conj (q.1.val (translate μ q.2 f) / q.1.val f) = (e.symm q.1 q.2 : ℂ) := by
    have hq' : q.1 = fourierAsCharacter μ (e.symm q.1) :=
      (e.apply_symm_apply q.1).symm.trans (he _)
    have heval (a : L1 μ) : q.1.val a = fourier μ a (e.symm q.1) :=
      (congrArg (fun Λ : ConvolutionCharacter μ => Λ.val a) hq').trans
        (fourierAsCharacter_apply μ _ _)
    have hphase : q.1.val (translate μ q.2 f) =
        conj (e.symm q.1 q.2 : ℂ) * q.1.val f := by
      rw [heval (translate μ q.2 f), heval f]
      exact fourier_translate μ (e.symm q.1) q.2 f
    rw [hphase, mul_div_cancel_right₀ _ hq, Complex.conj_conj]
  exact hratio.congr_of_eventuallyEq (hne.mono fun q hq => (hformula q hq).symm)

/-- The homeomorphism whose value at a group character is the corresponding
nonzero Fourier evaluation functional. -/
def fourierCharacterHomeomorph : PontryaginDual G ≃ₜ ConvolutionCharacter μ :=
  let e := Equiv.ofBijective (fourierAsCharacter μ) (bijective_fourierAsCharacter μ)
  { toEquiv := e
    continuous_toFun := continuous_fourierAsCharacter μ
    continuous_invFun := continuous_inverse_character μ e (fun _ => rfl) }

@[simp]
theorem fourierCharacterHomeomorph_apply (χ : PontryaginDual G) (f : L1 μ) :
    (fourierCharacterHomeomorph μ χ).val f = fourier μ f χ :=
  fourierAsCharacter_apply μ χ f

theorem fourier_character_homeomorph :
    ∃ e : PontryaginDual G ≃ₜ ConvolutionCharacter μ,
      ∀ χ f, (e χ).val f = fourier μ f χ :=
  ⟨fourierCharacterHomeomorph μ, fourierCharacterHomeomorph_apply μ⟩

end FourierAN06.LCA
