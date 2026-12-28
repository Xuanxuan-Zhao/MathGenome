import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.RayleighCount
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_06
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.ScalarSpectralMoments

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory Filter
open scoped InnerProductSpace ENat
namespace FourVolumeAnalysis.AN09
open RayleighSpec
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Operator ℂ H H} {E : ProjectionValuedMeasure ℝ H}

private theorem moment (h : PVMSpec.pvmIntegralValue E Complex.ofReal = A) :
    ∀ x : A.domain, Integrable (fun t : ℝ => t) (E.diagonalMeasure x) ∧
      (∫ t, t ∂E.diagonalMeasure x) = (⟪(x : H), A x⟫_ℂ).re := by
  obtain ⟨⟨C⟩, hc⟩ := realizationLaws E
  obtain ⟨hm, _, he⟩ := hc C
  rw [← (he _ Complex.measurable_ofReal).trans h, ← hm]
  intro x
  exact ⟨(ScalarSpectralMoments.integrable_of_domain C Complex.measurable_ofReal x).re,
    ScalarSpectralMoments.scalar_integral C Complex.measurable_ofReal x⟩

private theorem constantMoment (E : ProjectionValuedMeasure ℝ H) (x : H) (c : ℝ) :
    (∫ _ : ℝ, c ∂E.diagonalMeasure x) = c * ‖x‖ ^ 2 := by
  rw [integral_const, Measure.real, E.diagonalMeasure_univ,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

private theorem strictMoment (h : PVMSpec.pvmIntegralValue E Complex.ofReal = A)
    (x : A.domain) (hx : (x : H) ≠ 0) {c : ℝ} (hc : ∀ᵐ t ∂E.diagonalMeasure x, t < c) :
    (⟪(x : H), A x⟫_ℂ).re < c * ‖(x : H)‖ ^ 2 := by
  obtain ⟨hi, he⟩ := moment h x
  rw [← he, ← constantMoment E, ← sub_pos, ← integral_sub (integrable_const c) hi]
  apply (integral_pos_iff_support_of_nonneg_ae
    (hc.mono fun t ht => sub_nonneg.mpr ht.le) ((integrable_const c).sub hi)).mpr
  have hs : Function.support (fun t : ℝ => c - t) =ᵐ[E.diagonalMeasure x] Set.univ := by
    filter_upwards [hc] with t ht
    exact propext (iff_of_true (sub_pos.mpr ht).ne' (Set.mem_univ t))
  rw [measure_congr hs, E.diagonalMeasure_univ]
  exact ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hx) _)

private theorem inDomain (h : PVMSpec.pvmIntegralValue E Complex.ofReal = A)
    {x : H} {a b : ℝ} (ha : ∀ᵐ t ∂E.diagonalMeasure x, a ≤ t)
    (hb : ∀ᵐ t ∂E.diagonalMeasure x, t < b) : x ∈ A.domain := by
  rw [← h, (truncationLaws E _ Complex.measurable_ofReal).1]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((max (-a) b)^2)) ?_) ?_
  · filter_upwards [ha, hb] with t ht hu
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left (-a) b],
      hu.le.trans (le_max_right _ _)⟩
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem zeroBelow (h : PVMSpec.pvmIntegralValue E Complex.ofReal = A)
    (m : ℝ) (hm : ∀ x : A.domain, m * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re) :
    E (Set.Iio m) = 0 := by
  ext x
  have hn (n : ℕ) : E.diagonalMeasure x (Set.Ico (-(n : ℝ)) m) = 0 := by
    let B := Set.Ico (-(n : ℝ)) m
    have hs : ∀ᵐ t ∂E.diagonalMeasure (E B x), t ∈ B := by
      rw [projectionMeasure E x B measurableSet_Ico]
      exact ae_restrict_mem measurableSet_Ico
    have hl := hs.mono fun t ht => ht.1
    have hu := hs.mono fun t ht => ht.2
    let y : A.domain := ⟨E B x, inDomain h hl hu⟩
    have hz : E B x = 0 := by
      by_contra hx
      exact (strictMoment h y hx hu).not_ge (hm y)
    rw [E.diagonalMeasure_apply _ _ measurableSet_Ico, hz]
    simp
  have hz : E.diagonalMeasure x (Set.Iio m) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null hn)
    intro t ht
    obtain ⟨n, hnt⟩ := exists_nat_ge (-t)
    exact Set.mem_iUnion.mpr ⟨n, by exact ⟨by linarith, ht⟩⟩
  rw [E.diagonalMeasure_apply _ _ measurableSet_Iio] at hz
  change E (Set.Iio m) x = 0
  by_contra hx
  exact (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hx) 2)).ne' hz

private theorem aeAbove {x : H} {c : ℝ} (hz : E (Set.Iio c) x = 0) :
    ∀ᵐ t ∂E.diagonalMeasure x, c ≤ t := by
  rw [ae_iff]
  simp only [not_le]
  rw [show {t | t < c} = Set.Iio c from rfl, E.diagonalMeasure_apply _ _ measurableSet_Iio, hz]
  simp

private theorem perp_iff {x : H} {c : ℝ} :
    x ∈ (lowerRange E c)ᗮ ↔ E (Set.Iio c) x = 0 := by
  rw [Submodule.mem_orthogonal]
  have hs := (E.selfAdjoint _ (measurableSet_Iio (a := c))).isSymmetric
  constructor
  · intro hx
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    exact (hs _ x).symm.trans (hx _ ⟨_, rfl⟩)
  · rintro hz _ ⟨y, rfl⟩
    exact (hs y x).trans (by simp [hz])

private theorem countDimensions (A : Operator ℂ H H) (E : ProjectionValuedMeasure ℝ H) (c : ℝ)
    (hd : lowerRange E c ≤ A.domain)
    (hl : ∀ x : A.domain, (x : H) ∈ lowerRange E c → (x : H) ≠ 0 → quotient A x < c)
    (hu : ∀ x : A.domain, (x : H) ∈ (lowerRange E c)ᗮ → (x : H) ≠ 0 → c ≤ quotient A x) :
    (Module.rank ℂ (lowerRange E c)).toENat = sSup (trialDimensions A c) := by
  apply le_antisymm
  · refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
    obtain ⟨f, hf⟩ := Module.le_rank_iff_exists_linearMap.mp (Cardinal.natCast_le_toENat.mp hn)
    let g := (lowerRange E c).subtype.comp f
    have hg : Function.Injective g := Subtype.val_injective.comp hf
    have hs : g.range ≤ lowerRange E c := by
      rintro _ ⟨y, rfl⟩
      exact (f y).property
    refine le_sSup (s := trialDimensions A c) ⟨g.range, inferInstance, hs.trans hd,
      fun x hx => hl x (hs hx), ?_⟩
    rw [← Module.finrank_eq_rank, LinearMap.finrank_range_of_inj hg]
    simp
  · apply sSup_le
    rintro _ ⟨L, _, hL, hq, rfl⟩
    let p : L →ₗ[ℂ] lowerRange E c :=
      (E (Set.Iio c)).toLinearMap.rangeRestrict.comp L.subtype
    have hp : Function.Injective p := by
      apply (injective_iff_map_eq_zero p).mpr
      intro y hy
      apply Subtype.ext
      change (y : H) = 0
      by_contra hne
      let x : A.domain := ⟨y, hL y.property⟩
      exact (hq x y.property hne).not_ge
        (hu x (perp_iff.mpr (congrArg Subtype.val hy)) hne)
    exact OrderHom.mono (β := ℕ∞) Cardinal.toENat (p.rank_le_of_injective hp)

theorem rayleighCount : RayleighSpec.counting.{u} := by
  intro H _ _ _ A ha m hm
  constructor
  · have hn : SymmetricSpec.normal A := by
      refine ⟨?_, ha.1, ?_⟩
      · rw [ha.2]
        exact LinearPMap.adjoint_isClosed ha.1
      · rw [← ha.2]
    obtain ⟨_, F, _, hf, _⟩ := (normalSpectralRepresentation A hn).2.2.2.2 ha
    exact ⟨F, hf⟩
  intro E h
  have hz := zeroBelow h m hm
  refine ⟨hz, fun c => ?_⟩
  have hs (x : H) (hx : x ∈ lowerRange E c) : ∀ᵐ t ∂E.diagonalMeasure x, t < c := by
    obtain ⟨y, rfl⟩ := hx
    change ∀ᵐ t ∂E.diagonalMeasure (E (Set.Iio c) y), t < c
    rw [projectionMeasure E y _ measurableSet_Iio]
    exact ae_restrict_mem measurableSet_Iio
  have hd : lowerRange E c ≤ A.domain := fun x hx =>
    inDomain h (aeAbove (c := m) (by rw [hz]; rfl)) (hs x hx)
  have hl (x : A.domain) (hx : (x : H) ∈ lowerRange E c) (hne : (x : H) ≠ 0) :
      quotient A x < c :=
    (div_lt_iff₀ (pow_pos (norm_pos_iff.mpr hne) 2)).mpr (strictMoment h x hne (hs _ hx))
  have hu (x : A.domain) (hx : (x : H) ∈ (lowerRange E c)ᗮ) (hne : (x : H) ≠ 0) :
      c ≤ quotient A x := by
    obtain ⟨hi, he⟩ := moment h x
    apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hne) 2)).mpr
    rw [← constantMoment E, ← he]
    exact integral_mono_ae (integrable_const c) hi (aeAbove (perp_iff.mp hx))
  exact ⟨hd, hl, hu, countDimensions A E c hd hl hu⟩

end FourVolumeAnalysis.AN09
