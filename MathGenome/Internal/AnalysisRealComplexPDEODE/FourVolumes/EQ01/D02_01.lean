import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FormResolvent
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Evolution
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.HilleYosida

namespace FourVolumes.EQ01.D02_01
open ExpandedFA.Semigroups HilleYosida FourVolumeAnalysis.AN09
open C0SemigroupSpec
universe u v w

noncomputable section
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]
local instance : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
local instance : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X

private lemma undo (T : C0Semigroup 𝕜 X) (c : ℝ) :
    rescale (rescale T c) (-c) = T := by
  cases T
  unfold rescale
  congr 1
  funext t
  simp only [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

private lemma unshift (T : C0Semigroup 𝕜 X) (c : ℝ) (A : X →ₗ.[𝕜] X)
    (h : generatorValue T = translate A c) :
    generatorValue (rescale T c) = A := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨x,y⟩
  rw [mem_generator_graph_iff]
  constructor
  · intro hl
    have hr := hasGeneratorLimit_rescale (rescale T c) (-c) x y hl
    rw [undo] at hr
    have hg := (mem_generator_graph_iff T x _).mpr hr
    rw [h] at hg
    obtain ⟨z, hx, hz⟩ := (translate A c).mem_graph_iff.mp hg
    change (z : X) = x at hx
    change A z - algebraMap ℝ 𝕜 c • (z : X) = y + (-c) • x at hz
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul,
      hx, neg_smul, ← sub_eq_add_neg] at hz
    exact A.mem_graph_iff.mpr ⟨z, hx, sub_left_inj.mp hz⟩
  · intro hg
    obtain ⟨z, he⟩ := A.mem_graph_iff'.mp hg
    cases Prod.mk.inj he with
    | intro hx hy =>
      subst x y
      have g := (translate A c).mem_graph z
      have g' : ((z : X), translate A c z) ∈ (generatorValue T).graph := by
        rw [h]
        exact g
      have hl := hasGeneratorLimit_rescale T c z (translate A c z)
        ((mem_generator_graph_iff T _ _).mp g')
      simpa only [HasGeneratorLimit, translate_apply, Algebra.algebraMap_eq_smul_one, smul_assoc,
        one_smul, sub_add_cancel] using hl
end

theorem generation : Spec.generationType.{u,v,w} := by
  intro 𝕜 V _ _ _ _ H _ _ _ i a α ω hα ha
  let B := OperatorForm.Spec.part i a
  let A := translate (-B) ω
  obtain ⟨hd, hdense, hr⟩ := FormResolvent.formResolvent i a α ω hα ha
  have diss := (lumerPhillips_hilbert A).mpr (by
    intro x
    change RCLike.re (inner 𝕜 (x : H) (-B x - algebraMap ℝ 𝕜 ω • (x : H))) ≤ 0
    rw [← neg_add', RCLike.algebraMap_eq_ofReal]
    exact hd x)
  have full : ExpandedFA.Semigroups.LumerPhillipsSpec.FullRange A 1 := by
    obtain ⟨R, _, hR, _⟩ := hr 1 one_pos
    intro y
    refine ⟨R y, ?_⟩
    change algebraMap ℝ 𝕜 1 • (R y : H) - (-B (R y) - algebraMap ℝ 𝕜 ω • (R y : H)) = y
    have e : B (R y) + ((ω + 1 : ℝ) : 𝕜) • (R y : H) = y := hR y
    rw [RCLike.ofReal_add, add_smul] at e
    rw [RCLike.algebraMap_eq_ofReal]
    exact Eq.trans (by abel) e
  obtain ⟨T, hT, hb⟩ := (lumerPhillips_generation A hdense).mpr ⟨diss, 1, one_pos, full⟩
  refine ⟨rescale T ω, unshift T ω (-B) hT, fun t => ?_⟩
  simpa only [one_mul] using (rescale_bound T ω 1 le_rfl hb).2 t

end FourVolumes.EQ01.D02_01
