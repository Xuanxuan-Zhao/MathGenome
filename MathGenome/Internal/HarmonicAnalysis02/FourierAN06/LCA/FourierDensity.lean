import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.CharacterTopology
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierDensity
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartV.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-! The Fourier transform into (C₀) and its uniform density on the Pontryagin dual. -/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ComplexConjugate ZeroAtInfty

namespace FourierAN06.LCA

open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters
  (L1 fourierLinear fourier_norm_le exists_compact_approximation_L1)

universe u

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- A superlevel set of a Fourier transform at any positive threshold is compact:
it pulls back a closed subset of the compact space of characters with zero adjoined. -/
theorem isCompact_fourier_superlevel (f : L1 μ) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {χ : PontryaginDual G | ε ≤ ‖fourier μ f χ‖} := by
  let K : Set (WeakDual ℂ (L1 μ)) :=
    insert 0 (convolutionCharacterSet μ) ∩ {Λ | ε ≤ ‖Λ f‖}
  let e := fourierCharacterHomeomorph μ
  let j : PontryaginDual G → WeakDual ℂ (L1 μ) := Subtype.val ∘ e
  have hK : IsCompact K :=
    (convolution_characters_with_zero μ).1.inter_right
      (isClosed_le continuous_const (WeakDual.eval_continuous f).norm)
  have hKj : K ⊆ range j := by
    intro Λ hΛ
    have hΛc : Λ ∈ convolutionCharacterSet μ := by
      rcases mem_insert_iff.mp hΛ.1 with rfl | h
      · have hzero := hΛ.2
        change ε ≤ ‖(0 : ℂ)‖ at hzero
        rw [norm_zero] at hzero
        exact (hε.not_ge hzero).elim
      · exact h
    obtain ⟨χ, hχ⟩ := e.surjective ⟨Λ, hΛc⟩
    exact ⟨χ, congrArg Subtype.val hχ⟩
  have hj : IsInducing j := IsInducing.subtypeVal.comp e.isInducing
  convert hj.isCompact_preimage' hK hKj using 1
  ext χ
  simp only [K, mem_preimage, mem_inter_iff, mem_ofPred_eq, j, Function.comp_apply, e,
    fourierCharacterHomeomorph_apply]
  exact ⟨fun h => ⟨mem_insert_of_mem 0 (fourierCharacterHomeomorph μ χ).property, h⟩, And.right⟩

/-- The L¹ Fourier transform tends to zero at infinity in the dual group. -/
theorem fourier_zero_at_infty (f : L1 μ) :
    Tendsto (fourier μ f) (cocompact (PontryaginDual G)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(isCompact_fourier_superlevel μ f hε).compl_mem_cocompact] with χ hχ
  exact dist_zero_right (fourier μ f χ) ▸ lt_of_not_ge hχ

private def fourierC0Value (f : L1 μ) : C₀(PontryaginDual G, ℂ) where
  toFun := fourier μ f
  continuous_toFun := continuous_fourierIntegral μ (L1.integrable_coeFn f)
  zero_at_infty' := fourier_zero_at_infty μ f

/-- The (C₀)-valued Fourier transform as a continuous complex-linear map on L¹. -/
def fourierC0 : L1 μ →L[ℂ] C₀(PontryaginDual G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fourierC0Value μ
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun χ => (fourierLinear μ χ).map_add f g
      map_smul' := fun c f => ZeroAtInftyContinuousMap.ext fun χ => (fourierLinear μ χ).map_smul c f }
    1 (fun f => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
        (fun χ => fourier_norm_le μ χ f))

@[simp]
theorem fourierC0_apply (f : L1 μ) (χ : PontryaginDual G) :
    fourierC0 μ f χ = fourier μ f χ := rfl

theorem fourier_mem_C0 (f : L1 μ) :
    ∃ F : C₀(PontryaginDual G, ℂ), (F : PontryaginDual G → ℂ) = fourier μ f :=
  ⟨fourierC0 μ f, rfl⟩

theorem norm_fourierC0_le : ‖fourierC0 μ‖ ≤ 1 := by
  unfold fourierC0
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private def fourierSubalgebra : NonUnitalSubalgebra ℂ C₀(PontryaginDual G, ℂ) where
  toSubmodule := (fourierC0 μ).toLinearMap.range
  mul_mem' := by
    rintro F H ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨convolution μ f g, ZeroAtInftyContinuousMap.ext (fourier_convolution μ · f g)⟩

/-- The (C₀)-valued Fourier transforms have dense range in the uniform norm. -/
theorem denseRange_fourierC0 : DenseRange (fourierC0 μ) := by
  change Dense (fourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ))
  apply ExpandedFA.PartV.StoneWeierstrass.complex_c0_dense
  · intro χ ψ hχψ
    let e := fourierCharacterHomeomorph μ
    have hne : (e χ).val ≠ (e ψ).val := fun h => hχψ (e.injective (Subtype.ext h))
    obtain ⟨f, hf⟩ : ∃ f : L1 μ, (e χ).val f ≠ (e ψ).val f := by
      by_contra! heq
      exact hne (WeakDual.toStrongDual.injective (ContinuousLinearMap.ext heq))
    refine ⟨fourierC0 μ f, ⟨f, rfl⟩, ?_⟩
    simpa only [e, fourierCharacterHomeomorph_apply, fourierC0_apply] using hf
  · intro χ
    let Λ := (fourierCharacterHomeomorph μ χ).val
    have hΛ : Λ ≠ 0 := (fourierCharacterHomeomorph μ χ).property.1
    obtain ⟨f, hf⟩ : ∃ f : L1 μ, Λ f ≠ 0 := by
      by_contra! heq
      exact hΛ (WeakDual.toStrongDual.injective (ContinuousLinearMap.ext heq))
    refine ⟨fourierC0 μ f, ⟨f, rfl⟩, ?_⟩
    simpa only [Λ, fourierCharacterHomeomorph_apply, fourierC0_apply] using hf
  · rintro F ⟨f, rfl⟩
    refine ⟨involutionL1 μ f, ZeroAtInftyContinuousMap.ext fun χ => ?_⟩
    change fourier μ (involutionL1 μ f) χ = conj (fourier μ f χ)
    exact congrFun (fourier_involution μ f) χ

theorem fourier_dense :
    Dense {F : C₀(PontryaginDual G, ℂ) |
      ∃ f : L1 μ, (F : PontryaginDual G → ℂ) = fourier μ f} :=
  (denseRange_fourierC0 μ).mono (by rintro F ⟨f, rfl⟩; exact ⟨f, rfl⟩)

private theorem fourierC0_eq_integral_of_ae {f : L1 μ} {g : G → ℂ}
    (hfg : f =ᵐ[μ] g) (χ : PontryaginDual G) :
    fourierC0 μ f χ = fourierIntegral μ g χ := by
  apply integral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- The (C₀)-valued Fourier transform of a compactly supported continuous function. -/
def fourierCompactC0 (g : C_c(G, ℂ)) : C₀(PontryaginDual G, ℂ) :=
  fourierC0 μ ((g.integrable (μ := μ)).toL1 g)

@[simp]
theorem fourierCompactC0_apply (g : C_c(G, ℂ)) (χ : PontryaginDual G) :
    fourierCompactC0 μ g χ = fourierIntegral μ g χ :=
  fourierC0_eq_integral_of_ae μ (g.integrable (μ := μ)).coeFn_toL1 χ

/-- Compactly supported continuous inputs suffice for uniform Fourier approximation. -/
theorem denseRange_fourierCompactC0 : DenseRange (fourierCompactC0 μ) := by
  intro F
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ :=
    Metric.mem_closure_iff.mp (denseRange_fourierC0 μ F) (ε / 2) (half_pos hε)
  obtain ⟨a, g, hg, hgc, hag, hdist⟩ := exists_compact_approximation_L1 μ f (half_pos hε)
  let φ : C_c(G, ℂ) := ⟨⟨g, hg⟩, hgc⟩
  have hφ : fourierCompactC0 μ φ = fourierC0 μ a :=
    ZeroAtInftyContinuousMap.ext fun χ =>
      (fourierCompactC0_apply μ φ χ).trans (fourierC0_eq_integral_of_ae μ hag χ).symm
  have hLip : LipschitzWith 1 (fourierC0 μ) := by
    apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
    simpa only [NNReal.coe_one] using norm_fourierC0_le μ
  refine ⟨fourierCompactC0 μ φ, ⟨φ, rfl⟩, ?_⟩
  rw [hφ]
  have hdiff : dist (fourierC0 μ f) (fourierC0 μ a) ≤ dist f a := by
    simpa only [NNReal.coe_one, one_mul] using hLip.dist_le_mul f a
  calc
    dist F (fourierC0 μ a) ≤ dist F (fourierC0 μ f) + dist (fourierC0 μ f) (fourierC0 μ a) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hf (hdiff.trans hdist)
    _ = ε := add_halves ε

theorem fourier_compact_dense :
    Dense {F : C₀(PontryaginDual G, ℂ) |
      ∃ f : C_c(G, ℂ), (F : PontryaginDual G → ℂ) = fourierIntegral μ f} :=
  (denseRange_fourierCompactC0 μ).mono (by
    rintro F ⟨f, rfl⟩
    exact ⟨f, funext (fourierCompactC0_apply μ f)⟩)

end FourierAN06.LCA
