import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U203.Classes

/-! R057-D11-203. Descent of the zero-extended convolution to classes. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
open D11.Ch03 D11.Ch11.ConvolutionBound
open D11.Ch11.ConvolutionYoung (l1_representatives)
open D11.Ch10.QuotientConstruction
open Specs.D11.Ch03.LebesgueMeasures Specs.D11.Ch10.QuotientConstruction
namespace NotesR057.D11.U203.Classes
open Specs.NotesR057.D11.U203.Classes

abbrev classConvolution : classConvolution_type := classConvolution_value
abbrev projectConvolution : projectConvolution_type := projectConvolution_value

theorem representatives : Specs.NotesR057.D11.U203.Classes.representatives := by
  intro d _ 𝕜 _ _ _ p hp
  let := lebesgueSpace_value d
  intro k f mk mf hk hf
  obtain ⟨hi, mc, hc, _⟩ := young d 𝕜 p hp.out k f mk mf hk hf
  refine ⟨hi, zero_extension d 𝕜 k f, mc, hc, ?_⟩
  let K := hk.toLp k
  let F := hf.toLp f
  have hKF := (young d 𝕜 p hp.out K F (Lp.stronglyMeasurable K).measurable
    (Lp.stronglyMeasurable F).measurable (Lp.memLp K) (Lp.memLp F)).2.2.1
  exact quotient_independence d 𝕜 p K k F f (Lp.memLp K) hk (Lp.memLp F) hf hKF hc
    (Lp.toLp_coeFn K _) (Lp.toLp_coeFn F _)

theorem norm_le : Specs.NotesR057.D11.U203.Classes.norm_le := by
  intro d _ 𝕜 _ _ _ p hp
  let := lebesgueSpace_value d
  intro K F
  obtain ⟨hc, hb⟩ := quotient_bound d 𝕜 p K F (Lp.stronglyMeasurable K).measurable
    (Lp.stronglyMeasurable F).measurable (Lp.memLp K) (Lp.memLp F)
  rw [Lp.toLp_coeFn, Lp.toLp_coeFn] at hb
  exact hb

theorem eq_l1 : Specs.NotesR057.D11.U203.Classes.eq_l1 := by
  intro d _ 𝕜 _ _ _
  let := lebesgueSpace_value d
  funext K F
  obtain ⟨_, _, hc, he⟩ := l1_representatives d 𝕜 K F (Lp.stronglyMeasurable K).measurable
    (Lp.stronglyMeasurable F).measurable (Lp.memLp K) (Lp.memLp F)
  rw [Lp.toLp_coeFn, Lp.toLp_coeFn] at he
  exact he.symm

theorem project_apply : Specs.NotesR057.D11.U203.Classes.project_apply := by
  intro d _ 𝕜 _ _ _ p hp
  let := lebesgueSpace_value d
  intro K F
  exact (nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) p).apply_symm_apply _

theorem project_norm_le : Specs.NotesR057.D11.U203.Classes.project_norm_le := by
  intro d _ 𝕜 _ _ _ p hp
  let := lebesgueSpace_value d
  intro K F
  let E := nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) p
  let E₁ := nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) 1
  rw [← E.norm_map (projectConvolution_value d 𝕜 p K F), project_apply d 𝕜 p K F,
    ← E₁.norm_map K, ← E.norm_map F]
  exact norm_le d 𝕜 p _ _

theorem project_representatives : Specs.NotesR057.D11.U203.Classes.project_representatives := by
  intro d _ 𝕜 _ _ _ p hp
  let := lebesgueSpace_value d
  intro k f mk mf hk hf
  obtain ⟨hi, hz, mc, hc, he⟩ := representatives d 𝕜 p k f mk mf hk hf
  refine ⟨hi, hz, mc, hc, ?_⟩
  apply (nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) p).injective
  rw [project_apply d 𝕜 p]
  exact he

end NotesR057.D11.U203.Classes
