import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_10
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PearsonVariation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveReduction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmImage

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory Filter
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open scoped Topology
namespace FourVolumeAnalysis.AN09
open WaveSpec FourVolumeAnalysis.AN09.Specs
universe u v
variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] in
private theorem limitOfTail (Z : ℝ → H) (T : ℝ → ℝ) (K : ℝ)
    (ht : Tendsto T atTop (𝓝 0))
    (hb : ∀ q r, ‖Z q - Z r‖ ^ 2 ≤ K * Real.sqrt (T (min q r))) :
    ∃ y, Tendsto Z atTop (𝓝 y) := by
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  have hl : Tendsto (fun t => K * Real.sqrt (T t)) atTop (𝓝 0) := by
    simpa using ht.sqrt.const_mul K
  obtain ⟨s, hs⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (pow_pos hε 2)))
  refine ⟨Z '' Set.Ici s, image_mem_map (Ici_mem_atTop s), ?_⟩
  rintro _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩
  rw [dist_eq_norm]
  have he := (hb q r).trans_lt (hs _ (le_min hq hr))
  nlinarith

private theorem positiveLimit (A₀ : Operator ℂ H₀ H₀) (A : Operator ℂ H H)
    (h₀ : selfAdjoint A₀) (h : selfAdjoint A) (J C : H₀ →L[ℂ] H)
    (hd : DuhamelSpec.domainCondition A₀ A J C) (hc : MemSchattenValue 1 C) :
    WaveExistsValue true A h A₀ h₀ J := by
  refine waveExists_of_dense true A h A₀ h₀ J _ (boundedDensity_dense A₀ h₀).ge ?_
  rintro x ⟨w, hw, hp, hm, he⟩
  obtain ⟨a,b,_,_,_,_,hv⟩ := pearsonVariation A₀ A h₀ h J C hd hc
  obtain ⟨_,_,ht,_,hb⟩ := hv x w hw hp hm he
  exact limitOfTail _ _ _ ht hb

private theorem reflectIntegral (E : ProjectionValuedMeasure ℝ H) :
    PVMSpec.pvmIntegralValue (PVMSpec.pvmImageValue E Neg.neg measurable_neg) Complex.ofReal =
      -PVMSpec.pvmIntegralValue E Complex.ofReal := by
  rw [((pvmImageLaws E Neg.neg measurable_neg).2.2.1 _ Complex.measurable_ofReal).1]
  let g : ℝ → ℂ := Complex.ofReal ∘ Neg.neg
  have hg : Measurable g := Complex.measurable_ofReal.comp measurable_neg
  have h₁ := truncationLaws E g hg
  have h₂ := truncationLaws E Complex.ofReal Complex.measurable_ofReal
  obtain ⟨⟨B⟩,hB⟩ := realizationLaws E
  have hn (n : ℕ) : E.spectralIntegral (truncation g n) =
      -E.spectralIntegral (truncation Complex.ofReal n) := by
    rw [← (hB B).2.1 _ (boundedMeasurable_truncation hg n),
      ← (hB B).2.1 _ (boundedMeasurable_truncation Complex.measurable_ofReal n)]
    have eq : truncation g n = (-1 : ℂ) • truncation Complex.ofReal n := by
      funext x
      by_cases hx : |x| ≤ (n : ℝ) <;> simp [truncation, Set.indicator, g, hx]
    rw [eq, B.smul _ _ (boundedMeasurable_truncation Complex.measurable_ofReal n), neg_one_smul]
  apply LinearPMap.ext
  · ext x
    rw [LinearPMap.neg_domain, h₁.1, h₂.1]
    simp [g]
  · intro x hx hy
    have ht := h₁.2.2.2.2.1 ⟨x,hx⟩
    simp_rw [hn, neg_apply] at ht
    exact tendsto_nhds_unique ht (h₂.2.2.2.2.1 ⟨x,hy⟩).neg


private theorem reflected (A : Operator ℂ H H) (h : selfAdjoint A) :
    PVMSpec.pvmIntegralValue (PVMSpec.pvmImageValue (realResolutionValue A h) Neg.neg measurable_neg)
      Complex.ofReal = -A := by
  rw [reflectIntegral, realResolution_integral A h]

private theorem selfAdjointNeg (A : Operator ℂ H H) (h : selfAdjoint A) :
    selfAdjoint (-A) := by
  rw [← reflected A h]
  have ht := truncationLaws (PVMSpec.pvmImageValue (realResolutionValue A h) Neg.neg measurable_neg)
    Complex.ofReal Complex.measurable_ofReal
  refine ⟨ht.2.1, ?_⟩
  have ha := ht.2.2.2.1
  rw [show star Complex.ofReal = Complex.ofReal by funext x; simp] at ha
  exact ha.symm

private theorem reflectResolution (A : Operator ℂ H H) (h : selfAdjoint A)
    (hn : selfAdjoint (-A)) (B : Set ℝ) (hb : MeasurableSet B) :
    realResolutionValue (-A) hn B = realResolutionValue A h (Neg.neg ⁻¹' B) := by
  obtain ⟨_,h₁⟩ := stoneRealResolution _ _ (realResolution_integral (-A) hn)
  obtain ⟨_,h₂⟩ := stoneRealResolution _ _ (reflected A h)
  have he := (h₁ _ (Complex.measurable_re hb)).trans (h₂ _ (Complex.measurable_re hb)).symm
  exact he

private theorem reflectWave (A : Operator ℂ H H) (h : selfAdjoint A)
    (hn : selfAdjoint (-A)) (t : ℝ) :
    waveEvolutionValue (-A) hn t = waveEvolutionValue A h (-t) := by
  let E := realResolutionValue (-A) hn
  let F := PVMSpec.pvmImageValue (realResolutionValue A h) Neg.neg measurable_neg
  have hs (a : SimpleFunc ℝ ℂ) : E.simpleIntegral a = F.simpleIntegral a := by
    classical
    change (∑ z ∈ a.range, z • E (a ⁻¹' {z})) = ∑ z ∈ a.range, z • F (a ⁻¹' {z})
    exact Finset.sum_congr rfl fun z _ =>
      congrArg (z • ·) (reflectResolution A h hn _ (a.measurableSet_fiber z))
  obtain ⟨⟨a,ha⟩,hl⟩ := (boundedIntegral E).2 _ (waveSymbol_bounded t)
  have he := hl a ha
  simp_rw [hs] at he
  refine (tendsto_nhds_unique he (((boundedIntegral F).2 _ (waveSymbol_bounded t)).2 a ha)).trans ?_
  refine (spectralIntegral_image _ _ _ _ (waveSymbol_bounded t)).trans ?_
  apply congrArg (realResolutionValue A h).spectralIntegral
  funext x
  simp

private theorem acReflect (A : Operator ℂ H H) (h : selfAdjoint A)
    (hn : selfAdjoint (-A)) : acSpaceValue A h ≤ acSpaceValue (-A) hn := by
  intro x hx
  unfold acSpaceValue at hx ⊢
  rw [Submodule.mem_iInf] at hx ⊢
  intro N
  change realResolutionValue (-A) hn N.val x = 0
  rw [reflectResolution A h hn _ N.property.1]
  exact hx ⟨_, measurable_neg N.property.1,
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      N.property.1.nullMeasurableSet).trans N.property.2⟩

theorem pearsonCriterion : PearsonSpec.criterion.{u,v} := by
  intro H₀ _ _ _ H _ _ _ A₀ A h₀ h J C hd hc
  refine ⟨positiveLimit A₀ A h₀ h J C hd hc, ?_⟩
  have hn := selfAdjointNeg A h
  have hn₀ := selfAdjointNeg A₀ h₀
  -- Negating J as well as both generators keeps the commutator equal to C.
  have hd' : DuhamelSpec.domainCondition (-A₀) (-A) (-J) C := by
    intro x
    obtain ⟨z,hz,he⟩ := A.mem_graph_iff.mp (hd x)
    change (z : H) = J x at hz
    change A z = J (A₀ x) + C x at he
    refine (-A).mem_graph_iff.mpr ⟨-z, ?_, ?_⟩
    · exact congrArg Neg.neg hz
    · change -(A (-z)) = -(J (-(A₀ x))) + C x
      rw [LinearPMap.map_neg, neg_neg, map_neg, neg_neg, he]
  obtain ⟨W,hw⟩ := positiveLimit _ _ hn₀ hn (-J) C hd' hc
  refine waveExists_of_dense false A h A₀ h₀ J (acSpaceValue A₀ h₀ : Set H₀)
    subset_closure ?_
  intro x hx
  let := (acClosed (-A₀) hn₀).completeSpace_coe
  have he : acProjectionValue (-A₀) hn₀ x = x :=
    Submodule.starProjection_eq_self_iff.mpr (acReflect A₀ h₀ hn₀ hx)
  refine ⟨-W x, ?_⟩
  have ht := ((hw x).comp (show Tendsto (fun t : ℝ => -t) atBot
    (waveTimeValue true) from tendsto_neg_atBot_atTop)).neg
  simpa only [waveTimeValue, Bool.false_eq_true, ite_false, Function.comp_def, he, reflectWave A h hn, reflectWave A₀ h₀ hn₀,
    neg_neg, neg_apply, map_neg] using ht

end FourVolumeAnalysis.AN09
