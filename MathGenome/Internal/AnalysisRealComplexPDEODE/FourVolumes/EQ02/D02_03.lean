import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACPrimitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CantorPath

open Set MeasureTheory FourVolumes.AN01

namespace FourVolumes.EQ02.D02_03
universe u

theorem iff_integral :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E},
    LocalCaratheodory U f → OrdConnected I → GraphIn U I x → s ∈ I →
    ((LocallyACOn I x ∧ (∀ᵐ t ∂volume.restrict I, HasDerivAt x (f t (x t)) t) ∧ x s = ξ) ↔
      ContinuousOn x I ∧ ∀ t ∈ I, x t = ξ + ∫ r in s..t, f r (x r)) :=
  @ACPrimitive.iff_integral

theorem cantor_counterexample :
  LocalCaratheodory (univ : Set (ℝ × ℝ)) (fun _ _ => 0) ∧
  ContinuousOn cantorPath (Icc 0 1) ∧ cantorPath 0 = 0 ∧
  (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt cantorPath 0 t) ∧
  (¬ (∀ t ∈ Icc (0 : ℝ) 1, cantorPath t = 0 + ∫ _r in (0 : ℝ)..t, (0 : ℝ))) ∧
  ¬ LocallyACOn (Icc 0 1) cantorPath := by
  have hf : LocalCaratheodory (univ : Set (ℝ × ℝ)) (fun _ _ => 0) := by
    refine ⟨isOpen_univ, ?_⟩
    intro z _
    refine ⟨z.1 - 1, z.1 + 1, 1, one_pos, subset_univ _, ?_, subset_univ _,
      fun _ _ => aemeasurable_const, Filter.Eventually.of_forall (fun _ => continuousOn_const),
      fun _ => 0, integrableOn_zero, Filter.Eventually.of_forall (fun _ => le_rfl),
      Filter.Eventually.of_forall (fun _ _ _ => by simp)⟩
    exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _))
  obtain ⟨hc, _, _, h0, h1⟩ := cantorPath_properties
  have hd := ae_restrict_of_ae (s := Icc (0 : ℝ) 1) cantorPath_derivative_zero
  have fail : ¬ (∀ t ∈ Icc (0 : ℝ) 1, cantorPath t = 0 + ∫ _r in (0 : ℝ)..t, (0 : ℝ)) := by
    intro h
    simpa [h1] using h 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨hf, hc, h0, hd, fail, fun hac => fail ?_⟩
  exact ((iff_integral (x := cantorPath) hf ordConnected_Icc (fun _ _ => mem_univ _)
    (left_mem_Icc.mpr zero_le_one)).mp ⟨hac, hd, h0⟩).2

end FourVolumes.EQ02.D02_03
