import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelSurjective
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.ConvolutionSquares
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.RepresentingMeasures
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PlancherelIsometry
/-! The orthogonal complement of the range of the Fourier isometry is zero. -/

noncomputable section

open Filter MeasureTheory Set
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace

namespace FourierAN06.LCA

universe u

open private inverseComplex_withDensity from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.RepresentingMeasures

section DensityRegularity

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [NormedAddCommGroup E]

/-- The measure given by the norm of an integrable density is compact-inner regular.
Only the restriction to the essential support of the density is σ-finite. -/
private theorem innerRegular_withDensity_enorm (m : Measure X) [m.Regular]
    {d : X → E} (hd : Integrable d m) :
    (m.withDensity (fun x => ‖d x‖ₑ)).InnerRegular := by
  obtain ⟨S, hS, hdS, hσ⟩ := hd.aefinStronglyMeasurable.exists_set_sigmaFinite
  let w := fun x => ‖d x‖ₑ
  let mS := m.restrict S
  let : SigmaFinite mS := hσ
  have hzero : (m.restrict Sᶜ).withDensity w = 0 := by
    rw [withDensity_congr_ae (show w =ᵐ[m.restrict Sᶜ] 0 from by
      filter_upwards [hdS] with x hx
      simp [w, show d x = 0 from hx]), withDensity_zero]
  have hrestrict : m.withDensity w = mS.withDensity w := calc
    _ = (mS + m.restrict Sᶜ).withDensity w :=
      congrArg (fun μ : Measure X => μ.withDensity w)
        (Measure.restrict_add_restrict_compl hS).symm
    _ = _ := by rw [withDensity_add_measure, hzero, add_zero]
  change (m.withDensity w).InnerRegular
  rw [hrestrict]
  let ν := mS.withDensity w
  have hfin : (∫⁻ x, w x ∂mS) ≠ ∞ :=
    (hd.mono_measure Measure.restrict_le_self).2.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity hfin
  let : Measure.InnerRegularCompactLTTop mS := by
    dsimp [mS]
    infer_instance
  change ν.InnerRegular
  constructor
  intro A hA r hr
  let B : ℕ → Set X := fun n => A ∩ spanningSets mS n
  have hB_meas (n : ℕ) : MeasurableSet (B n) := hA.inter (measurableSet_spanningSets mS n)
  have hB_mono : Monotone B := monotone_const.inter (monotone_spanningSets mS)
  have hB_union : (⋃ n, B n) = A := by simp [B, ← inter_iUnion, iUnion_spanningSets]
  rw [← hB_union, hB_mono.measure_iUnion] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
  have hB_fin : mS (B n) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top mS n)).ne
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_pos_setLIntegral_lt_of_measure_lt hfin (tsub_pos_iff_lt.mpr hn).ne'
  obtain ⟨K, hKB, hK, hdiff⟩ := (hB_meas n).exists_isCompact_sdiff_lt hB_fin hδ.ne'
  refine ⟨K, hKB.trans inter_subset_left, hK, ?_⟩
  have herror : ν (B n \ K) < ν (B n) - r := by
    rw [show ν (B n \ K) = ∫⁻ x in B n \ K, w x ∂mS from
      withDensity_apply _ ((hB_meas n).diff hK.measurableSet)]
    exact hsmall _ hdiff
  exact lt_of_tsub_lt_tsub_left (le_measure_sdiff.trans_lt herror)

end DensityRegularity

section Orthogonality

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

local notation "Gdual" => PontryaginDual G

variable (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (m : Measure (PontryaginDual G))

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
private theorem fourierIntegral_leftTranslate (h : G → ℂ) (x : G) (χ : Gdual) :
    fourierIntegral μ (fun t => h (x⁻¹ * t)) χ =
      conj (characterEval x χ) * fourierIntegral μ h χ := by
  change (∫ t, h (x⁻¹ * t) * conj (characterEval t χ) ∂μ) =
    conj (characterEval x χ) * ∫ t, h t * conj (characterEval t χ) ∂μ
  rw [← integral_const_mul]
  calc
    _ = ∫ t, h (x⁻¹ * (x * t)) * conj (characterEval (x * t) χ) ∂μ :=
      (integral_mul_left_eq_self (μ := μ)
        (fun t => h (x⁻¹ * t) * conj (characterEval t χ)) x).symm
    _ = _ := by
      congr 1 with t
      simp only [inv_mul_cancel_left, characterEval, map_mul, Circle.coe_mul]
      ring

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem isComplexRadon_withDensity [m.Regular] {d : Gdual → ℂ}
    (hd : Integrable d m) : isComplexRadon (m.withDensityᵥ d) := by
  apply (D11.Ch19.complexRadon_iff_variation _).mpr
  apply (D11.Ch18.isRadon_iff_regular _).mpr
  have : (m.withDensity (fun χ => ‖d χ‖ₑ)).InnerRegular := innerRegular_withDensity_enorm m hd
  have : IsFiniteMeasure (m.withDensity (fun χ => ‖d χ‖ₑ)) := isFiniteMeasure_withDensity hd.2.ne
  change (m.withDensityᵥ d).variation.Regular
  rw [Measure.variation_withDensityᵥ hd]
  infer_instance

private theorem orthogonal_fourier_product_ae_zero [m.Regular]
    (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 m)
    (hT : Specs.FourierAN06.LCA.agreesWithFourierIntegral μ m T)
    (g : Lp ℂ 2 m) (hg : ∀ f, ⟪T f, g⟫_ℂ = 0) (h : C_c(G, ℂ)) :
    (fun χ => g χ * conj (fourierIntegral μ h χ)) =ᵐ[m] 0 := by
  have hh₁ : Integrable (h : G → ℂ) μ :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  have hh₂ : MemLp (h : G → ℂ) 2 μ :=
    h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport
  let d : Gdual → ℂ := fun χ => g χ * conj (fourierIntegral μ h χ)
  have hd : Integrable d m := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (T (hh₂.toLp h)) g
    apply hi.congr
    filter_upwards [hT h hh₁ hh₂] with χ hχ
    change (T (hh₂.toLp h)) χ = fourierIntegral μ h χ at hχ
    rw [RCLike.inner_apply, hχ]
  have hinv : inverseComplex (m.withDensityᵥ d) = inverseComplex (m.withDensityᵥ (0 : Gdual → ℂ)) := by
    funext x
    rw [inverseComplex_withDensity m hd x, inverseComplex_withDensity m (integrable_zero _ _ _) x]
    simp only [Pi.zero_apply, mul_zero, integral_zero]
    let hx : G → ℂ := fun t => h (x⁻¹ * t)
    have hpres := measurePreserving_mul_left μ x⁻¹
    have hx₁ : Integrable hx μ := hpres.integrable_comp_of_integrable hh₁
    have hx₂ : MemLp hx 2 μ := hh₂.comp_measurePreserving hpres
    rw [← hg (hx₂.toLp hx), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT hx hx₁ hx₂] with χ hχ
    change (T (hx₂.toLp hx)) χ = fourierIntegral μ hx χ at hχ
    rw [RCLike.inner_apply, hχ, fourierIntegral_leftTranslate μ (h : G → ℂ) x χ,
      map_mul, starRingEnd_self_apply]
    simp only [d]
    ring
  have hν := inverse_complex_injective μ
    (isComplexRadon_withDensity m hd)
    (isComplexRadon_withDensity m (integrable_zero Gdual ℂ m)) hinv
  exact (hd.withDensityᵥ_eq_iff (integrable_zero _ _ _)).mp hν

private theorem ae_zero_of_fourier_products [m.Regular]
    (g : Lp ℂ 2 m)
    (hg : ∀ h : C_c(G, ℂ), (fun χ => g χ * conj (fourierIntegral μ h χ)) =ᵐ[m] 0) :
    g = 0 := by
  classical
  let U (h : C_c(G, ℂ)) : Set Gdual := {χ | fourierIntegral μ h χ ≠ 0}
  have hU_open (h : C_c(G, ℂ)) : IsOpen (U h) :=
    isOpen_ne_fun (continuous_fourierIntegral μ
      (h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport)) continuous_const
  have hcover : (⋃ h, U h) = univ := by
    apply eq_univ_of_forall
    intro χ
    obtain ⟨h, hh⟩ := exists_fourier_convolutionSquare_pos μ χ
    rw [fourier_convolutionSquare, Complex.ofReal_re] at hh
    refine mem_iUnion.mpr ⟨h, ?_⟩
    change fourierIntegral μ h χ ≠ 0
    intro hz
    simp [hz] at hh
  have hKzero (K : Set Gdual) (hK : IsCompact K) :
      ∀ᵐ χ ∂m.restrict K, g χ = 0 := by
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open (by rw [hcover]; exact subset_univ _)
    have hfinite : ∀ᵐ χ ∂m.restrict K, ∀ h ∈ s, g χ * conj (fourierIntegral μ h χ) = 0 :=
      s.eventually_all.mpr fun h _ => ae_restrict_of_ae (hg h)
    filter_upwards [hfinite, ae_restrict_mem hK.measurableSet] with χ hχ hχK
    obtain ⟨h, hhs, hhU⟩ := mem_iUnion₂.mp (hs hχK)
    exact (mul_eq_zero.mp (hχ h hhs)).resolve_right ((map_ne_zero _).2 hhU)
  let d : Gdual → ℝ := fun χ => ‖g χ‖ ^ 2
  have hd : Integrable d m := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  let w : Gdual → ℝ≥0∞ := fun χ => ‖d χ‖ₑ
  let ν := m.withDensity w
  let : ν.InnerRegular := innerRegular_withDensity_enorm m hd
  have hmass : ν univ = 0 := by
    rw [MeasurableSet.univ.measure_eq_iSup_isCompact ν]
    simp only [ENNReal.iSup_eq_zero]
    intro K _ hK
    rw [show ν K = ∫⁻ χ in K, w χ ∂m from withDensity_apply _ hK.measurableSet]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hKzero K hK] with χ hχ
    simp [w, d, hχ]
  have hi : (∫⁻ χ, w χ ∂m) = 0 := by
    simpa only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hmass
  have hz := (lintegral_eq_zero_iff' hd.aestronglyMeasurable.enorm).mp hi
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := m)] with χ hχ h0
  rw [h0]
  simpa [w, d] using hχ

end Orthogonality

/-- The orthogonal complement vanishes by Fourier–Stieltjes uniqueness. -/
theorem plancherel_surjective_conditional :
    Specs.FourierAN06.LCA.plancherelSurjectiveProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm T hT
  let : m.Regular := hm.2.1
  let K := T.toLinearMap.range
  have hclosed : IsClosed (K : Set (Lp ℂ 2 m)) :=
    T.isometry.antilipschitzWith.isClosed_range T.isometry.uniformContinuous
  let : CompleteSpace K := hclosed.completeSpace_coe
  apply LinearMap.range_eq_top.mp
  change K = ⊤
  apply K.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun g hg => ?_
  rw [Submodule.mem_bot]
  apply ae_zero_of_fourier_products μ m g
  exact orthogonal_fourier_product_ae_zero μ m T hT g
    (fun f => K.inner_right_of_mem_orthogonal ⟨f, rfl⟩ hg)

/-- The agreeing isometry becomes the unique unitary when the isometry premise is supplied. -/
theorem existsUnique_plancherelEquiv_conditional
    (hisom : Specs.FourierAN06.LCA.existsUniquePlancherelIsometryProp.{u}) :
    Specs.FourierAN06.LCA.existsUniquePlancherelEquivProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm
  obtain ⟨T, hT, huniq⟩ := hisom μ m hm
  have hsurj := plancherel_surjective_conditional μ m hm T hT
  let U := LinearIsometryEquiv.ofSurjective T hsurj
  have hUT : U.toLinearIsometry = T := by
    apply LinearIsometry.ext
    exact congrFun (LinearIsometryEquiv.coe_ofSurjective T hsurj)
  refine ⟨U, ?_, ?_⟩
  · change Specs.FourierAN06.LCA.agreesWithFourierIntegral μ m U.toLinearIsometry
    rwa [hUT]
  · intro V hV
    exact LinearIsometryEquiv.toLinearIsometry_injective ((huniq _ hV).trans hUT.symm)

end FourierAN06.LCA

universe v8_closure_6e7d6b527902e1a1_u0
theorem _root_.«FourierAN06».«LCA».«existsUnique_plancherelEquiv» : _root_.«Specs».«FourierAN06».«LCA».«existsUniquePlancherelEquivProp».{v8_closure_6e7d6b527902e1a1_u0} :=
  @_root_.«FourierAN06».«LCA».«existsUnique_plancherelEquiv_conditional».{v8_closure_6e7d6b527902e1a1_u0} (@_root_.«FourierAN06».«LCA».«existsUnique_plancherelIsometry».{v8_closure_6e7d6b527902e1a1_u0})
theorem _root_.«FourierAN06».«LCA».«plancherel_surjective» : _root_.«Specs».«FourierAN06».«LCA».«plancherelSurjectiveProp».{v8_closure_6e7d6b527902e1a1_u0} :=
  @_root_.«FourierAN06».«LCA».«plancherel_surjective_conditional».{v8_closure_6e7d6b527902e1a1_u0}
