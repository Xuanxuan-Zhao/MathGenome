import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Torus
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TorusNormalization

/-! Period changes and normalized integration on finite products of circles. -/

noncomputable section

open MeasureTheory Set

namespace AN06.Fourier

section Rescaling

variable (T U : ℝ) (d : ℕ) [hT : Fact (0 < T)] [hU : Fact (0 < U)]

/-- Rescale every coordinate from period `T` to period `U`. -/
def rescale : Torus T d ≃+ Torus U d :=
  TorusNormalizationSpec.rescale T U d

theorem rescale_formula (x : Fin d → ℝ) :
    rescale T U d (fun j => (x j : AddCircle T)) =
      fun j => ((U * x j / T : ℝ) : AddCircle U) := by
  funext j
  exact P102.Periodic.rescale_formula T U (x j)

private def rescaleHomeomorph : Torus T d ≃ₜ Torus U d :=
  Homeomorph.piCongrRight fun _ : Fin d =>
    AddCircle.homeomorphAddCircle T U hT.out.ne' hU.out.ne'

theorem continuous_rescale : Continuous (rescale T U d) :=
  (rescaleHomeomorph T U d).continuous

theorem continuous_rescale_symm : Continuous (rescale T U d).symm :=
  (rescaleHomeomorph T U d).symm.continuous

theorem rescale_measurePreserving :
    MeasurePreserving (rescale T U d) (haar T d) (haar U d) :=
  measurePreserving_pi _ _ (fun _ : Fin d => P102.Periodic.rescale_measure T U)

theorem rescale_mode (k : Frequency d) (x : Torus T d) :
    mode U d k (rescale T U d x) = mode T d k x := by
  change (∏ j, fourier (k j) (P102.Periodic.rescale T U (x j))) =
    ∏ j, fourier (k j) (x j)
  exact Finset.prod_congr rfl fun j _ => P102.Periodic.rescale_mode T U (k j) (x j)

theorem rescale_coefficient (f : Torus U d → ℂ) (k : Frequency d) :
    coefficient T d (f ∘ rescale T U d) k = coefficient U d f k := by
  change (∫ x, f (rescale T U d x) * mode T d (-k) x ∂haar T d) =
    ∫ y, f y * mode U d (-k) y ∂haar U d
  simp_rw [← rescale_mode T U d (-k)]
  exact (rescale_measurePreserving T U d).integral_comp
    (rescaleHomeomorph T U d).isClosedEmbedding.measurableEmbedding
    (fun y => f y * mode U d (-k) y)

theorem rescale_convolution (f g : Torus U d → ℂ) (x : Torus T d) :
    convolution T d (f ∘ rescale T U d) (g ∘ rescale T U d) x =
      convolution U d f g (rescale T U d x) := by
  change (∫ y, f (rescale T U d (x - y)) * g (rescale T U d y) ∂haar T d) =
    ∫ y, f (rescale T U d x - y) * g y ∂haar U d
  simp_rw [map_sub]
  exact (rescale_measurePreserving T U d).integral_comp
    (rescaleHomeomorph T U d).isClosedEmbedding.measurableEmbedding
    (fun y => f (rescale T U d x - y) * g y)

end Rescaling

/-- The coordinatewise quotient map from Euclidean space onto the torus. -/
def torusQuotient (T : ℝ) (d : ℕ) : (Fin d → ℝ) → Torus T d :=
  TorusNormalizationSpec.torusQuotient T d

/-- The fundamental cube based at `a` with each interval open on the left. -/
def fundamentalCube (T : ℝ) (d : ℕ) : (Fin d → ℝ) → Set (Fin d → ℝ) :=
  TorusNormalizationSpec.fundamentalCube T d

section FundamentalCube

variable (T : ℝ) (d : ℕ)

/-- Coordinate boundary faces are Lebesgue null. -/
theorem fundamentalCube_boundary (a : Fin d → ℝ) (s : Set (Fin d → ℝ))
    (hs₁ : (univ.pi fun j => Ioo (a j) (a j + T)) ⊆ s)
    (hs₂ : s ⊆ (univ.pi fun j => Icc (a j) (a j + T))) :
    volume.restrict s = volume.restrict (fundamentalCube T d a) := by
  apply Measure.restrict_congr_set
  rw [volume_pi]
  have hClosed := Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
    (s := univ) (f := a) (g := fun j => a j + T)
  have hHalfOpen := Measure.pi_Ioo_ae_eq_pi_Ioc (μ := fun _ : Fin d => (volume : Measure ℝ))
    (s := univ) (f := a) (g := fun j => a j + T)
  filter_upwards [hClosed, hHalfOpen] with x hc hh
  exact propext ⟨fun hx => hh.mp (hc.mpr (hs₂ hx)), fun hx => hs₁ (hh.mpr hx)⟩

variable [hT : Fact (0 < T)] (a : Fin d → ℝ)

private theorem normalizedCubeMeasure_eq_pi :
    ENNReal.ofReal ((T ^ d)⁻¹) • volume.restrict (fundamentalCube T d a) =
      Measure.pi fun j : Fin d => ENNReal.ofReal T⁻¹ • volume.restrict (Ioc (a j) (a j + T)) := by
  let μ (j : Fin d) : Measure ℝ := volume.restrict (Ioc (a j) (a j + T))
  let c := ENNReal.ofReal T⁻¹
  have (j : Fin d) : IsFiniteMeasure (c • μ j) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    change c * (volume.restrict (Ioc (a j) (a j + T))) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hc : c ^ d = ENNReal.ofReal ((T ^ d)⁻¹) := by
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hT.out.le), inv_pow]
  change _ = Measure.pi (fun j => c • μ j)
  rw [← hc, volume_pi, fundamentalCube, TorusNormalizationSpec.fundamentalCube,
    Measure.restrict_pi_pi]
  change c ^ d • Measure.pi μ = Measure.pi (fun j => c • μ j)
  symm
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem torusQuotient_measurePreserving :
    MeasurePreserving (torusQuotient T d)
      (ENNReal.ofReal ((T ^ d)⁻¹) • volume.restrict (fundamentalCube T d a)) (haar T d) := by
  rw [normalizedCubeMeasure_eq_pi]
  exact measurePreserving_pi _ _ (fun j : Fin d => P102.Periodic.interval_measure T (a j))

private def cubeEquiv : fundamentalCube T d a ≃ᵐ Torus T d :=
  let e : fundamentalCube T d a ≃ᵐ {x : Fin d → ℝ // ∀ j, x j ∈ Ioc (a j) (a j + T)} :=
    ⟨Equiv.subtypeEquivRight (fun _ => Set.mem_univ_pi), measurable_subtype_coe.subtype_mk,
      measurable_subtype_coe.subtype_mk⟩
  (e.trans MeasurableEquiv.subtypePiEquivPi).trans
    (MeasurableEquiv.piCongrRight fun j : Fin d => (AddCircle.measurableEquivIoc T (a j)).symm)

private theorem cubeEquiv_measurePreserving :
    MeasurePreserving (cubeEquiv T d a)
      (ENNReal.ofReal ((T ^ d)⁻¹) • volume.comap Subtype.val) (haar T d) := by
  have hs : MeasurableSet (fundamentalCube T d a) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  refine ⟨(cubeEquiv T d a).measurable, ?_⟩
  change Measure.map (torusQuotient T d ∘ Subtype.val)
    (ENNReal.ofReal ((T ^ d)⁻¹) • volume.comap Subtype.val) = _
  have hq := torusQuotient_measurePreserving T d a
  rw [← Measure.map_map hq.measurable measurable_subtype_coe,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    map_comap_subtype_coe hs]
  exact hq.map_eq

theorem integrableOn_fundamentalCube (f : Torus T d → ℂ) :
    IntegrableOn (f ∘ torusQuotient T d) (fundamentalCube T d a) ↔ Integrable f (haar T d) := by
  have hs : MeasurableSet (fundamentalCube T d a) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hc : ENNReal.ofReal ((T ^ d)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hT.out d))).ne'
  rw [integrableOn_iff_comap_subtypeVal hs, ← integrable_smul_measure hc ENNReal.ofReal_ne_top]
  exact (cubeEquiv_measurePreserving T d a).integrable_comp_emb (g := f)
    (cubeEquiv T d a).measurableEmbedding

theorem integral_fundamentalCube (f : Torus T d → ℂ) (hf : Integrable f (haar T d)) :
    (∫ x, f x ∂haar T d) =
      (T ^ d)⁻¹ • ∫ x in fundamentalCube T d a, f (torusQuotient T d x) := by
  have hq := torusQuotient_measurePreserving T d a
  have hmeas : AEStronglyMeasurable f _ := hq.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [← hq.map_eq, integral_map hq.aemeasurable hmeas, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hT.out.le d))]

end FundamentalCube

end AN06.Fourier
