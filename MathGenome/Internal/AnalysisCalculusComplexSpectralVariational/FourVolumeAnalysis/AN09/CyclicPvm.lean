import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CyclicPvm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmBounded
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory
open scoped ENNReal InnerProductSpace
namespace FourVolumeAnalysis.AN09
universe u v
variable {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def simpleEmbedding (μ : Measure Ω) [IsFiniteMeasure μ] :
    SimpleFunc Ω ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (f.memLp_of_isFiniteMeasure 2 μ).toLp f
  map_add' f g := MemLp.toLp_add (f.memLp_of_isFiniteMeasure 2 μ)
    (g.memLp_of_isFiniteMeasure 2 μ)
  map_smul' c f := MemLp.toLp_const_smul c (f.memLp_of_isFiniteMeasure 2 μ)

private lemma simpleDense (μ : Measure Ω) [IsFiniteMeasure μ] :
    DenseRange (simpleEmbedding μ) := by
  apply (Lp.simpleFunc.denseRange (μ := μ) (E := ℂ) (p := 2) (by simp)).mono
  rintro _ ⟨f, rfl⟩
  exact ⟨Lp.simpleFunc.toSimpleFunc f, congrArg Subtype.val (Lp.simpleFunc.toLp_toSimpleFunc f)⟩

private def simpleOrbit (E : ProjectionValuedMeasure Ω H) (x : H) :
    SimpleFunc Ω ℂ →ₗ[ℂ] H where
  toFun f := E.simpleIntegral f x
  map_add' f g := by rw [E.simpleIntegral_add]; rfl
  map_smul' c f := by rw [E.simpleIntegral_smul]; rfl

private lemma orbitRange (E : ProjectionValuedMeasure Ω H) (x : H) :
    LinearMap.range (simpleOrbit E x) =
    Submodule.span ℂ {y : H | ∃ B, MeasurableSet B ∧ E B x = y} := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    change E.simpleIntegral f x ∈ _
    rw [E.simpleIntegral_apply]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ c
      (Submodule.subset_span ⟨_, f.measurableSet_fiber c, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨(SimpleFunc.const Ω (1 : ℂ)).restrict B, ?_⟩
    change E.simpleIntegral _ x = _
    rw [← E.spectralIntegral_simple, SimpleFunc.coe_restrict _ hB,
      SimpleFunc.coe_const]
    exact congrArg (fun T : H →L[ℂ] H => T x) ((boundedCalculus.2 E).2.1 B hB)

private lemma orbitNorm (E : ProjectionValuedMeasure Ω H) (x : H) (f : SimpleFunc Ω ℂ) :
    ‖simpleOrbit E x f‖ = ‖simpleEmbedding (E.diagonalMeasure x) f‖ := by
  let μ := E.diagonalMeasure x
  let g := simpleEmbedding μ f
  have he : g =ᵐ[μ] f := (f.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp
  have hn : ‖g‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner g g)]
    apply integral_congr_ae
    filter_upwards [he] with s hs
    simp only [hs, inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((E.simpleIntegral_norm_sq_integral f x).trans hn.symm)

private def indMul (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) (hB : MeasurableSet B) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
    (indicatorConstLp ∞ hB (measure_ne_top μ B) (1 : ℂ))

private lemma indMul_simple (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Set Ω) (hB : MeasurableSet B) (f : SimpleFunc Ω ℂ) :
    indMul μ B hB (simpleEmbedding μ f) = simpleEmbedding μ (f.restrict B) := by
  let a := indicatorConstLp ∞ hB (measure_ne_top μ B) (1 : ℂ)
  have ha : a =ᵐ[μ] B.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hf : simpleEmbedding μ f =ᵐ[μ] f := (f.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp
  have hr : simpleEmbedding μ (f.restrict B) =ᵐ[μ] f.restrict B :=
    ((f.restrict B).memLp_of_isFiniteMeasure 2 μ).coeFn_toLp
  have hm : indMul μ B hB (simpleEmbedding μ f) =ᵐ[μ]
      fun s => a s * simpleEmbedding μ f s :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) a (simpleEmbedding μ f)
  apply Lp.ext
  filter_upwards [hm, ha, hf, hr] with s hs h₁ h₂ h₃
  rw [hs, h₁, h₂, h₃, SimpleFunc.coe_restrict f hB]
  by_cases h : s ∈ B <;> simp [h]

private lemma integral_restrict_left (E : ProjectionValuedMeasure Ω H)
    (B : Set Ω) (hB : MeasurableSet B) (f : SimpleFunc Ω ℂ) :
    E.spectralIntegral (f.restrict B) = E B * E.spectralIntegral f := by
  have he : ⇑(f.restrict B) = B.indicator (fun _ => (1 : ℂ)) * ⇑f := by
    rw [SimpleFunc.coe_restrict f hB]
    funext s
    by_cases h : s ∈ B <;> simp [h]
  rw [he, E.spectralIntegral_mul _ _
    (BorelNormSpectrum.bounded_indicator B hB (BorelNormSpectrum.bounded_const 1))
    (Spec.IsBoundedMeasurable.simple f), (boundedCalculus.2 E).2.1 B hB]

theorem cyclicPvm : PVMSpec.cyclicPvm.{u,v} := by
  intro Ω H _ _ _ _ E x
  let μ := E.diagonalMeasure x
  let K := (Submodule.span ℂ {y : H | ∃ B, MeasurableSet B ∧ E B x = y}).topologicalClosure
  let j := simpleEmbedding μ
  let w := simpleOrbit E x
  have hK : K = (LinearMap.range w).topologicalClosure := by rw [orbitRange]
  let v : SimpleFunc Ω ℂ →ₗ[ℂ] K := w.codRestrict K (by
    intro f
    rw [hK]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self w f))
  have hv : DenseRange v := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact (le_of_eq hK : K ≤ (LinearMap.range w).topologicalClosure) y.property
  have hj : DenseRange j := simpleDense μ
  have hn : ∀ f, ‖v f‖ = ‖j f‖ := orbitNorm E x
  let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] K :=
    (LinearEquiv.refl ℂ (SimpleFunc Ω ℂ)).extendOfIsometry j v hj hv hn
  have hu (f : SimpleFunc Ω ℂ) : (U (j f) : H) = E.spectralIntegral f x := by
    have he : U (j f) = v f := LinearEquiv.extendOfIsometry_eq
      (LinearEquiv.refl ℂ (SimpleFunc Ω ℂ)) j v hj hv hn f
    rw [he, E.spectralIntegral_simple]
    rfl
  refine ⟨U, hu, ?_⟩
  intro B hB
  have ht (g : Lp ℂ 2 μ) : (U (indMul μ B hB g) : H) = E B (U g) := by
    have hc : Continuous (fun z => (U z : H)) := continuous_subtype_val.comp U.continuous
    apply congrFun (hj.equalizer (hc.comp (indMul μ B hB).continuous)
      ((E B).continuous.comp hc) ?_) g
    funext f
    change (U (indMul μ B hB (simpleEmbedding μ f)) : H) = E B (U (j f))
    rw [indMul_simple, hu]
    rw [hu, integral_restrict_left E B hB]
    rfl
  have hi : ∀ y ∈ K, E B y ∈ K := by
    intro y hy
    obtain ⟨g, hg⟩ := U.surjective ⟨y, hy⟩
    have he := ht g
    rw [hg] at he
    exact he ▸ (U (indMul μ B hB g)).property
  refine ⟨hi, ?_, ht⟩
  intro y hy
  apply (K.mem_orthogonal _).mpr
  intro z hz
  rw [← E.inner_left B hB]
  exact (K.mem_orthogonal _).mp hy _ (hi z hz)

end FourVolumeAnalysis.AN09
