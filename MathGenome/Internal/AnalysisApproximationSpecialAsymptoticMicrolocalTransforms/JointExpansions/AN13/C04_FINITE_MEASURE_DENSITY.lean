import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C04_FINITE_MEASURE_DENSITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C03_LP_DENSITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_COMPACT_REGULARITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.OrthogonalFamily

noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal
namespace JointExpansions.AN13
variable {I : Set ℝ} [CompactSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    {𝕜 : Type} [RCLike 𝕜]


private lemma completeSystem (q : ℕ → ℝ[X])
    (hq : IsOrthogonalFamily (μ.map Subtype.val) q)
    (z : C(I, 𝕜)) (P : ℕ → 𝕜[X])
    (he : ∀ i (x : I), (P i).eval (z x) = (((q i).eval x.val : ℝ) : 𝕜))
    (hs : ∀ n, Submodule.span 𝕜 (P '' Set.Iic n) = degreeLE 𝕜 n)
    (hd : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      DenseRange (fun g : (aeval (R := 𝕜) z).range => ContinuousMap.toLp p μ 𝕜 (g : C(I, 𝕜)))) :
    CompletePolynomialSystem μ (fun i => aeval z (P i)) := by
  have dense (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
      Dense (Submodule.span 𝕜 (Set.range fun i => ContinuousMap.toLp p μ 𝕜 (aeval z (P i))) :
        Set (Lp 𝕜 p μ)) := by
    apply (hd p hp).mono
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨f, rfl⟩ := hg
    let T := (ContinuousMap.toLp p μ 𝕜 (E := 𝕜)).toLinearMap.comp (aeval (R := 𝕜) z).toLinearMap
    have hf : f ∈ Submodule.span 𝕜 (P '' Set.Iic f.natDegree) := by
      rw [hs, mem_degreeLE]
      exact degree_le_natDegree
    have hm := Submodule.mem_map_of_mem (f := T) hf
    rw [Submodule.map_span, Set.image_image] at hm
    exact Submodule.span_mono (Set.image_subset_range _ _) hm
  refine ⟨dense, ?_⟩
  let v := fun i => ContinuousMap.toLp 2 μ 𝕜 (aeval z (P i))
  have ha (i : ℕ) : ⇑(v i) =ᵐ[μ] fun x : I => (((q i).eval x.val : ℝ) : 𝕜) := by
    apply (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := 𝕜) (aeval z (P i))).trans
    exact Filter.Eventually.of_forall fun x => (aeval_continuousMap_apply _ _ _).trans (he i x)
  have ho : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have e := hq.orthonormal j i
    unfold polyPair at e
    rw [integral_map (f := fun x : ℝ => (q j).eval x * (q i).eval x) measurable_subtype_coe.aemeasurable
      (((q j).continuous.mul (q i).continuous).aestronglyMeasurable)] at e
    calc
      _ = ∫ x : I, (((q j).eval x.val * (q i).eval x.val : ℝ) : 𝕜) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ha i, ha j] with x hi hj
        simp only [hi, hj, RCLike.inner_apply, RCLike.conj_ofReal, RCLike.ofReal_mul]
      _ = _ := by rw [integral_ofReal, e]; simp [eq_comm]
  have hcl : ⊤ ≤ (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
    fun x _ => dense 2 (by simp) x
  exact ⟨HilbertBasis.mk ho hcl, HilbertBasis.coe_mk ho hcl⟩

omit [CompactSpace I] in
private lemma coordSeparates (z : C(I, 𝕜)) (hz : Function.Injective z) :
    (aeval (R := 𝕜) z).range.SeparatesPoints := by
  intro x y h
  exact ⟨z, ⟨z, ⟨X, aeval_X z⟩, rfl⟩, hz.ne h⟩

theorem finiteMeasureDensity : finiteMeasureDensitySpec := by
  intro I _ μ _ hi
  have hr : μ.Regular := (compactRegularity μ).2
  refine ⟨(orthogonalFamily I (isCompact_iff_compactSpace.mpr inferInstance) μ hi).2.2, ?_⟩
  intro q hq
  constructor
  · let z : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    refine completeSystem μ q hq z q (fun _ _ => rfl) hq.real_span ?_
    intro p _ hp
    exact (realAlgebraLpDensity μ p hp _ (coordSeparates z Subtype.val_injective)).1
  · let z : C(I, ℂ) := ⟨fun x => (x.val : ℂ),
      Complex.continuous_ofReal.comp continuous_subtype_val⟩
    refine completeSystem μ q hq z (fun i => (q i).map Complex.ofRealHom)
      (fun i x => eval_map_apply (p := q i) Complex.ofRealHom x.val) hq.complex_span ?_
    intro p _ hp
    have hz : Function.Injective z := Complex.ofReal_injective.comp Subtype.val_injective
    refine (complexAlgebraLpDensity μ p hp _ (coordSeparates z hz) ?_).1
    rintro _ ⟨f, rfl⟩
    refine ⟨f.map (starRingEnd ℂ), ?_⟩
    ext x
    change aeval z (f.map (starRingEnd ℂ)) x = star (aeval z f x)
    rw [aeval_continuousMap_apply, aeval_continuousMap_apply]
    have e := eval_map_apply (p := f) (starRingEnd ℂ) (z x)
    have hx : starRingEnd ℂ (z x) = z x := Complex.conj_ofReal _
    rw [hx] at e
    exact e

end JointExpansions.AN13
