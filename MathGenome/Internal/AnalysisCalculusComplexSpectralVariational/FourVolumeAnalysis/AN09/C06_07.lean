import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ClassicalDuhamel
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.BoundedPerturbation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open ExpandedFA ExpandedFA.Semigroups C0SemigroupSpec GeneratorDeterminesSemigroup
open ExpandedFA.Semigroups.BoundedPerturbationSpec Set
open scoped NNReal

namespace FourVolumeAnalysis.AN09
noncomputable section
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]
local instance : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X

private theorem volterra_domain (T S : C0Semigroup 𝕜 X) (B : X →L[𝕜] X)
    (he : boundedSum (generatorValue T) B = generatorValue S)
    (t : ℝ≥0) (x : (generatorValue S).domain) :
    S.operators t x = T.operators t x +
      ∫ s in (0 : ℝ)..(t : ℝ), T.operators ((t : ℝ) - s).toNNReal
        (B (S.operators s.toNNReal x)) := by
  let z := fun s : ℝ => S.operators s.toNNReal x
  have hc : Continuous z := (S.continuous_orbit x).comp continuous_real_toNNReal
  have hf := classical_duhamel T t z (fun s => B (z s))
    (B.continuous.comp hc).continuousOn (by
      intro s hs
      obtain ⟨h, ha, hd⟩ := generator_orbit_derivative S x s hs.1
      have hu : ∃ hy : z s ∈ (generatorValue S).domain,
          HasDerivWithinAt z (generatorValue S ⟨z s, hy⟩) (Icc 0 (t : ℝ)) s :=
        ⟨h, by rw [show generatorValue S ⟨z s, h⟩ = _ from ha]
               exact hd.mono Icc_subset_Ici_self⟩
      rw [← he] at hu
      exact hu) t ⟨t.property, le_rfl⟩
  simpa only [z, Real.toNNReal_zero, C0Semigroup.zero_apply, Real.toNNReal_coe] using hf

theorem perturbation_volterra (T S : C0Semigroup 𝕜 X) (B : X →L[𝕜] X)
    (he : boundedSum (generatorValue T) B = generatorValue S)
    (t : ℝ≥0) (x : X) :
    S.operators t x = T.operators t x +
      ∫ s in (0 : ℝ)..(t : ℝ), T.operators ((t : ℝ) - s).toNNReal
        (B (S.operators s.toNNReal x)) := by
  let f := fun (y : X) (s : ℝ) => T.operators ((t : ℝ) - s).toNNReal
    (B (S.operators s.toNNReal y))
  have hc : Continuous f.uncurry := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact tendsto_apply T
      ((continuous_real_toNNReal.comp (continuous_const.sub continuous_snd)).tendsto p)
      ((B.continuous.tendsto _).comp (tendsto_apply S
        ((continuous_real_toNNReal.comp continuous_snd).tendsto p) (continuous_fst.tendsto p)))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hc 0 (t : ℝ)
  have hcl := isClosed_eq (S.operators t).continuous ((T.operators t).continuous.add hi)
  exact closure_minimal (fun y hy => volterra_domain T S B he t ⟨y, hy⟩) hcl
    ((semigroup_growth_and_graph S).2.2 x)

end

theorem bounded_perturbation : BoundedPerturbationSpec.statement := by
  intro 𝕜 X _ _ _ _ A T B M ω hA hb
  change A = generatorValue T at hA
  subst A
  rcases subsingleton_or_nontrivial X with h | h
  · refine ⟨T, LinearPMap.ext rfl (by intros; exact Subsingleton.elim _ _),
      fun _ _ => Subsingleton.elim _ _, ?_⟩
    have hz : B = 0 := by ext; exact Subsingleton.elim _ _
    simpa only [hz, norm_zero, mul_zero, add_zero] using hb
  · have hM : 1 ≤ M := by
      simpa only [T.at_zero, ContinuousLinearMap.norm_id, NNReal.coe_zero, mul_zero,
        Real.exp_zero, mul_one] using hb 0
    obtain ⟨S, he, hs⟩ := BoundedPerturbation.generation (generatorValue T) T B M ω
      rfl ⟨hM, hb⟩
    exact ⟨S, he, perturbation_volterra T S B he, hs.2⟩

end FourVolumeAnalysis.AN09
