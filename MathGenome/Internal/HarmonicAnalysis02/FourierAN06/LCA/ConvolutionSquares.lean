import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.GroupAlgebra
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.Bochner
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.ConvolutionSquares

/-! Convolution squares used to construct compatible dual Haar measure. -/

noncomputable section

open MeasureTheory Set
open scoped CompactlySupported ComplexConjugate Pointwise

namespace FourierAN06.LCA

universe u

open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters
  (convolution_ae_of_continuous_compact)

abbrev convolutionSquare {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (h : G → ℂ) : G → ℂ :=
  convolutionIntegral μ h (involution h)

private theorem convolutionSquare_apply {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (h : G → ℂ) (x : G) :
    convolutionSquare μ h x = ∫ t, h t * conj (h (x⁻¹ * t)) ∂μ := by
  change (∫ t, h t * conj (h ((t⁻¹ * x)⁻¹)) ∂μ) = _
  simp only [mul_inv_rev, inv_inv]


section

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- The pointwise square is continuous and supported in the difference of the
topological support of the input with itself. -/
theorem convolutionSquare_continuous_compact (h : C_c(G, ℂ)) :
    Continuous (convolutionSquare μ h) ∧ HasCompactSupport (convolutionSquare μ h) ∧
      tsupport (convolutionSquare μ h) ⊆ tsupport h * (tsupport h)⁻¹ := by
  have hcompact : IsCompact (tsupport h * (tsupport h)⁻¹) :=
    h.hasCompactSupport.mul h.hasCompactSupport.inv
  have hsupport : tsupport (convolutionSquare μ h) ⊆ tsupport h * (tsupport h)⁻¹ := by
    apply closure_minimal _ hcompact.isClosed
    intro x hx
    by_contra hnot
    apply hx
    rw [convolutionSquare_apply]
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun t => by
      by_contra hne
      obtain ⟨ht, hxt⟩ := mul_ne_zero_iff.mp hne
      have hxt' : h (x⁻¹ * t) ≠ 0 := fun heq => hxt (by simp [heq])
      apply hnot
      exact ⟨t, subset_tsupport h ht, (x⁻¹ * t)⁻¹,
        inv_mem_inv.mpr (subset_tsupport h hxt'), by simp⟩
  refine ⟨?_, hcompact.of_isClosed_subset isClosed_closure hsupport, hsupport⟩
  simp_rw [show convolutionSquare μ h = fun x => ∫ t, h t * conj (h (x⁻¹ * t)) ∂μ
    from funext (convolutionSquare_apply μ h)]
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (μ := μ) h.hasCompactSupport
    ((h.continuous.comp continuous_snd).mul (Complex.continuous_conj.comp
      (h.continuous.comp (continuous_fst.inv.mul continuous_snd)))).continuousOn
    (fun _ t _ ht => by rw [show h t = 0 from image_eq_zero_of_notMem_tsupport ht, zero_mul])

/-- The quadratic form is the integral of a squared norm of a finite sum of translates. -/
theorem convolutionSquare_positiveDefinite (h : C_c(G, ℂ)) :
    IsPositiveDefinite (convolutionSquare μ h) := by
  classical
  intro n x c
  let a (i : Fin n) (t : G) := c i * h ((x i)⁻¹ * t)
  have ha (i : Fin n) : Continuous (a i) :=
    continuous_const.mul (h.continuous.comp (continuous_const.mul continuous_id))
  have hka (i : Fin n) : HasCompactSupport (a i) :=
    (h.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (x i)⁻¹)).mul_left
  have hterm (i j : Fin n) : Integrable (fun t => a i t * conj (a j t)) μ :=
    ((ha i).mul (Complex.continuous_conj.comp (ha j))).integrable_of_hasCompactSupport
      (hka i).mul_right
  have hentry (i j : Fin n) : c i * conj (c j) * convolutionSquare μ h ((x i)⁻¹ * x j) =
      ∫ t, a i t * conj (a j t) ∂μ := by
    rw [convolutionSquare_apply, ← integral_const_mul]
    calc
      _ = ∫ t, c i * conj (c j) *
          (h ((x i)⁻¹ * t) * conj (h (((x i)⁻¹ * x j)⁻¹ * ((x i)⁻¹ * t)))) ∂μ :=
        (integral_mul_left_eq_self (μ := μ)
          (fun t => c i * conj (c j) * (h t * conj (h (((x i)⁻¹ * x j)⁻¹ * t))))
          (x i)⁻¹).symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by
          simp only [a, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, map_mul]
          ac_rfl
  have hsum : (∑ i, ∑ j, c i * conj (c j) * convolutionSquare μ h ((x i)⁻¹ * x j)) =
      ((∫ t, ‖∑ i, a i t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simp_rw [hentry]
    have hj (i : Fin n) : (∑ j, ∫ t, a i t * conj (a j t) ∂μ) =
        ∫ t, ∑ j, a i t * conj (a j t) ∂μ :=
      (integral_finsetSum Finset.univ fun j _ => hterm i j).symm
    simp_rw [hj]
    rw [← integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ fun j _ => hterm i j),
      ← integral_complex_ofReal]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change (∑ i, ∑ j, a i t * conj (a j t)) = ((‖∑ i, a i t‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
  change (∑ i, ∑ j, c i * conj (c j) * convolutionSquare μ h ((x i)⁻¹ * x j)).im = 0 ∧ _
  rw [hsum, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ => sq_nonneg _⟩

/-- The value at the identity is the integral of the squared norm. -/
theorem convolutionSquare_one (h : C_c(G, ℂ)) :
    convolutionSquare μ h 1 = ((∫ x, ‖h x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [convolutionSquare_apply, ← integral_complex_ofReal]
  simp only [inv_one, one_mul, Complex.mul_conj', Complex.ofReal_pow]

/-- The Fourier transform of the convolution square is the squared modulus. -/
theorem fourier_convolutionSquare (h : C_c(G, ℂ)) (χ : PontryaginDual G) :
    fourierIntegral μ (convolutionSquare μ h) χ =
      ((‖fourierIntegral μ h χ‖ ^ 2 : ℝ) : ℂ) := by
  have hfi := h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport (μ := μ)
  let f := hfi.toL1 h
  have hgc : Continuous (involution h) :=
    Complex.continuous_conj.comp (h.continuous.comp continuous_inv)
  have hgk : HasCompactSupport (involution h) :=
    (h.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)).comp_left (g := conj) (by simp)
  have hgi := hgc.integrable_of_hasCompactSupport hgk (μ := μ)
  let g := hgi.toL1 (involution h)
  have hg : g = involutionL1 μ f := by
    apply Lp.ext
    refine hgi.coeFn_toL1.trans ((involutionL1_ae μ f).trans ?_).symm
    exact (hfi.coeFn_toL1.comp_tendsto
      (Measure.measurePreserving_inv μ).quasiMeasurePreserving.tendsto_ae).fun_comp conj
  have hconv : convolution μ f g =ᵐ[μ] convolutionSquare μ h :=
    convolution_ae_of_continuous_compact μ h.continuous h.hasCompactSupport hgc hgk
  have hf : fourier μ f χ = fourierIntegral μ h χ :=
    congrFun (AN06.Groups.fourier_eq_of_ae_eq _ hfi.coeFn_toL1) χ
  calc
    fourierIntegral μ (convolutionSquare μ h) χ = fourier μ (convolution μ f g) χ :=
      (congrFun (AN06.Groups.fourier_eq_of_ae_eq _ hconv) χ).symm
    _ = fourier μ f χ * conj (fourier μ f χ) := by
      rw [fourier_convolution, hg, fourier_involution]
    _ = _ := by rw [hf, Complex.mul_conj', Complex.ofReal_pow]

/-- The square has a finite positive Radon representative with the stated mass. -/
theorem convolutionSquare_representingMeasure (h : C_c(G, ℂ)) :
    ∃ ν : Measure (PontryaginDual G), ∃ _ : IsFiniteMeasure ν,
      ν.Regular ∧ convolutionSquare μ h = inversePositive ν ∧
        (ν univ).toReal = (eLpNorm (h : G → ℂ) 2 μ).toReal ^ 2 := by
  have hb := bochner (convolutionSquare μ h) (convolutionSquare_continuous_compact μ h).1
  obtain ⟨ν, ⟨hfin, hreg, heq⟩, _⟩ := hb.1.mp (convolutionSquare_positiveDefinite μ h)
  let : IsFiniteMeasure ν := hfin
  refine ⟨ν, hfin, hreg, heq, ?_⟩
  have hmass := hb.2 ν hreg heq
  rw [convolutionSquare_one μ h] at hmass
  have hmem : MemLp (h : G → ℂ) 2 μ :=
    h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport
  have hnonneg : 0 ≤ (∫ t, ‖h t‖ ^ 2 ∂μ : ℝ) := integral_nonneg fun _ => sq_nonneg _
  rw [show (ν univ).toReal = (∫ t, ‖h t‖ ^ 2 ∂μ : ℝ) from Complex.ofReal_injective hmass,
    hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.toReal_ofReal
    (Real.rpow_nonneg hnonneg _)]
  rw [← Real.rpow_mul_natCast hnonneg]
  norm_num

/-- A compactly supported test modulated by a given character has nonzero
Fourier transform there, giving a strictly positive convolution-square transform. -/
theorem exists_fourier_convolutionSquare_pos (χ : PontryaginDual G) :
    ∃ h : C_c(G, ℂ), 0 < (fourierIntegral μ (convolutionSquare μ h) χ).re := by
  obtain ⟨v, hvcomp, hv, hvne⟩ := exists_continuous_nonneg_pos (1 : G)
  have hvpos : 0 < ∫ t, v t ∂μ :=
    v.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hvcomp hv hvne
  let h : C_c(G, ℂ) := ⟨⟨fun t => (v t : ℂ) * (χ t : ℂ),
    (Complex.continuous_ofReal.comp v.continuous).mul
      (continuous_subtype_val.comp χ.continuous)⟩,
    (hvcomp.comp_left (g := Complex.ofReal) (by simp)).mul_right⟩
  have hfourier : fourierIntegral μ h χ = ((∫ t, v t ∂μ : ℝ) : ℂ) := by
    change (∫ t, ((v t : ℂ) * (χ t : ℂ)) * conj (χ t : ℂ) ∂μ) = _
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change (v t : ℂ) * (χ t : ℂ) * conj (χ t : ℂ) = (v t : ℂ)
      rw [mul_assoc, Complex.mul_conj', Circle.norm_coe]
      simp
  refine ⟨h, ?_⟩
  rw [fourier_convolutionSquare, Complex.ofReal_re, hfourier, Complex.norm_real,
    Real.norm_of_nonneg hvpos.le]
  exact pow_pos hvpos _

end

end FourierAN06.LCA
