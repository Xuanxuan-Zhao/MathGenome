import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.FourierDensity
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.DualTopologyAndDensity
import MathGenome.Internal.RealAnalysis.D11.Ch18.FiniteRadonBorelProduct
import MathGenome.Internal.RealAnalysis.D11.Ch19.CzeroDuality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Dual topology, Fourier density, and uniqueness of the Fourier–Stieltjes transform. -/

noncomputable section

open MeasureTheory Set
open scoped CompactlySupported ComplexConjugate ENNReal ZeroAtInfty

namespace FourierAN06.LCA

open D11.Ch14.Jordan (positivePart negativePart)
open D11.Ch18 (isRadon)
open D11.Ch19.CzeroDuality (complexFunctional complexMap complex_injective)

universe u

private theorem integrable_bounded_continuous_of_finite_radon
    {X E : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] (ν : @Measure X (borel X)) [IsFiniteMeasure ν]
    (hν : isRadon ν) {g : X → E} (hg : Continuous g) {c : ℝ}
    (hbound : ∀ x, ‖g x‖ ≤ c) : Integrable g ν := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨K, hK, _, hnull⟩ :=
    D11.Ch18.FiniteRadonBorelProduct.exists_compact_ae_exhaustion ν hν
      (measure_lt_top ν univ)
  apply (integrable_const c).mono'
  · refine aestronglyMeasurable_iff_aemeasurable_separable.2
      ⟨hg.measurable.aemeasurable, ⋃ n, g '' K n, ?_, ?_⟩
    · exact .iUnion fun n => ((hK n).image hg).isSeparable
    · have hae : ∀ᵐ x ∂ν, x ∈ ⋃ n, K n := by
        rw [ae_iff]
        exact hnull
      filter_upwards [hae] with x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n, mem_image_of_mem g hn⟩
  · exact ae_of_all _ hbound

private def integralContinuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, g x ∂μ
      map_add' := fun g h => integral_add' ((BoundedContinuousFunction.mkOfCompact g).integrable μ)
        ((BoundedContinuousFunction.mkOfCompact h).integrable μ)
      map_smul' := fun c g => integral_smul c (g : X → ℂ) }
    (μ.real univ) fun g => by
      change ‖∫ x, g x ∂μ‖ ≤ _
      simpa only [mul_comm] using
        norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ g.norm_coe_le_norm)

section Exchange

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- Test a Fourier–Stieltjes transform against a compactly supported function.
The exchange uses a Bochner integral in the continuous functions on the test
function's compact support. Finite Radon mass gives an almost everywhere
separable range for each Jordan-part integral. -/
theorem complexFunctional_fourierCompactC0
    (ν : ComplexMeasure (PontryaginDual G)) (hν : isComplexRadon ν)
    (f : C_c(G, ℂ)) :
    complexFunctional ν (fourierCompactC0 μ f) =
      ∫ x, f x * inverseComplex ν x⁻¹ ∂μ := by
  let K := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μK : Measure K := μ.comap Subtype.val
  let : IsFiniteMeasure μK := ⟨by
    rw [show μK = μ.comap Subtype.val from rfl,
      (MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply, Subtype.coe_image_univ]
    exact hK.measure_lt_top⟩
  let L := integralContinuousMap μK
  have hfzero (x : G) (hx : x ∉ K) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  let g : PontryaginDual G → C(K, ℂ) := fun χ =>
    ⟨fun x => f x * characterEval (x : G)⁻¹ χ,
      (f.continuous.comp continuous_subtype_val).mul
        (continuous_subtype_val.comp ((map_continuous χ).comp
          (continuous_inv.comp continuous_subtype_val)))⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : PontryaginDual G × K =>
      f (p.2 : G) * characterEval (p.2 : G)⁻¹ p.1)
    apply (f.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
    exact continuous_subtype_val.comp
      ((continuous_eval : Continuous (fun p : (G →ₜ* Circle) × G => p.1 p.2)).comp
        (continuous_fst.prodMk (continuous_inv.comp
          (continuous_subtype_val.comp continuous_snd))))
  have hgBound (χ : PontryaginDual G) :
      ‖g χ‖ ≤ ‖f.toContinuousMap.restrict K‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    change ‖f x * characterEval (x : G)⁻¹ χ‖ ≤ ‖f.toContinuousMap.restrict K‖
    rw [norm_mul, norm_characterEval, mul_one]
    exact (f.toContinuousMap.restrict K).norm_coe_le_norm x
  have hgInt (m : Measure (PontryaginDual G)) [IsFiniteMeasure m] (hm : isRadon m) :
      Integrable g m := integrable_bounded_continuous_of_finite_radon m hm hg hgBound
  have hL (χ : PontryaginDual G) : L (g χ) = fourierCompactC0 μ f χ := by
    rw [fourierCompactC0_apply]
    change (∫ x : K, f x * characterEval (x : G)⁻¹ χ ∂μK) = _
    rw [show μK = μ.comap Subtype.val from rfl,
      integral_subtype_comap hK.measurableSet (fun x : G => f x * characterEval x⁻¹ χ),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hfzero x hx, zero_mul])]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change f x * (χ (x⁻¹) : ℂ) = f x * conj (χ x : ℂ)
    rw [map_inv, Circle.coe_inv_eq_conj]
  have hparts : isRadon (positivePart ν.re) ∧ isRadon (negativePart ν.re) ∧
      isRadon (positivePart ν.im) ∧ isRadon (negativePart ν.im) :=
    ⟨hν.1.1, hν.1.2, hν.2.1, hν.2.2⟩
  have hpRe := hgInt _ hparts.1
  have hnRe := hgInt _ hparts.2.1
  have hpIm := hgInt _ hparts.2.2.1
  have hnIm := hgInt _ hparts.2.2.2
  let b : C(K, ℂ) :=
    ((∫ χ, g χ ∂(positivePart ν.re)) - (∫ χ, g χ ∂(negativePart ν.re))) +
    Complex.I • ((∫ χ, g χ ∂(positivePart ν.im)) - (∫ χ, g χ ∂(negativePart ν.im)))
  have hb (x : K) : b x = f x * inverseComplex ν (x : G)⁻¹ := by
    simp only [b, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.integral_apply hpRe, ContinuousMap.integral_apply hnRe,
      ContinuousMap.integral_apply hpIm, ContinuousMap.integral_apply hnIm]
    simp only [g, ContinuousMap.coe_mk, integral_const_mul, inverseComplex,
      D11.Ch14.ScalarIntegration.complexIntegral, smul_eq_mul]
    ring
  calc
    complexFunctional ν (fourierCompactC0 μ f) = L b := by
      simp only [b, map_add, map_sub, map_smul, ← L.integral_comp_comm hpRe,
        ← L.integral_comp_comm hnRe, ← L.integral_comp_comm hpIm,
        ← L.integral_comp_comm hnIm, hL, smul_eq_mul]
      rfl
    _ = ∫ x, f x * inverseComplex ν x⁻¹ ∂μ := by
      change (∫ x : K, b x ∂μK) = _
      simp_rw [hb]
      rw [show μK = μ.comap Subtype.val from rfl,
        integral_subtype_comap hK.measurableSet (fun x : G => f x * inverseComplex ν x⁻¹)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hfzero x hx, zero_mul])

end Exchange

/-- A finite complex Radon measure on the dual is determined by its inverse transform. -/
theorem inverse_complex_injective :
    Specs.FourierAN06.LCA.inverseComplexInjectiveProp := by
  intro G _ _ _ _ _ _ _ μ _ _ ν hν η hη h
  change FourierAN06.LCA.isComplexRadon ν at hν
  change FourierAN06.LCA.isComplexRadon η at hη
  change FourierAN06.LCA.inverseComplex ν = FourierAN06.LCA.inverseComplex η at h
  apply complex_injective ν η hν hη
  apply ContinuousLinearMap.ext
  intro F
  have heq : Set.EqOn (complexMap ν) (complexMap η) (range (fourierCompactC0 μ)) := by
    rintro _ ⟨f, rfl⟩
    change complexFunctional ν (fourierCompactC0 μ f) =
      complexFunctional η (fourierCompactC0 μ f)
    rw [complexFunctional_fourierCompactC0 μ ν hν, complexFunctional_fourierCompactC0 μ η hη, h]
  exact closure_minimal heq (isClosed_eq (complexMap ν).continuous (complexMap η).continuous)
    (denseRange_fourierCompactC0 μ F)

/-- The Pontryagin dual is an LCA group, with the weak-* model given by Fourier
evaluation. The Fourier transforms are dense in C₀ and the inverse transform
determines each finite complex Radon measure. -/
theorem dual_topology_and_density :
    Specs.FourierAN06.LCA.dualTopologyAndDensityProp := by
  intro G _ _ _ _ _ _ _ μ _ _
  obtain ⟨hlc, ht2, hgroup⟩ := pontryagin_dual_topology (G := G)
  exact ⟨hlc, ht2, hgroup, fourier_character_homeomorph μ, fourier_mem_C0 μ,
    fourier_dense μ, inverse_complex_injective μ⟩

end FourierAN06.LCA
