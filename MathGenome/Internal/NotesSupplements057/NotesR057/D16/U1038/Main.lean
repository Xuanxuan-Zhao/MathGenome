import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1038.RealFlux
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1038.Existence
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.GreenFormulas

open Set TopologicalSpace MeasureTheory
open ExpandedFA.Distributions ExpandedFA.Sobolev ExpandedFA.SmoothBoundaryDivergence

namespace NotesR057.D16.U1038

/-- R057-D16-1038. Smooth coordinate flux on bounded C¹ domains, for ℝ and ℂ. -/
theorem smoothFlux {d : ℕ} (Ω : Opens (Domain d))
    (hb : Bornology.IsBounded (Ω : Set (Domain d))) (hΩ : C1Extension.IsC1Domain Ω) :
    (∃ ν, IsC1OutwardNormal Ω ν) ∧
    ∀ {ν : Fin d → Domain d → ℝ}, IsC1OutwardNormal Ω ν →
    ∀ {𝕜 : Type} [RCLike 𝕜] {f : Domain d → 𝕜},
    ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∀ j : Fin d,
      IntegrableOn (fun x => fderiv ℝ f x (coordinateVector j)) (Ω : Set (Domain d)) ∧
      Integrable (fun x => f x * (ν j x : 𝕜)) (Trace.surfaceMeasure Ω) ∧
      (∫ x in (Ω : Set (Domain d)), fderiv ℝ f x (coordinateVector j)) =
        ∫ x, f x * (ν j x : 𝕜) ∂Trace.surfaceMeasure Ω := by
  refine ⟨exists_c1OutwardNormal Ω hb hΩ, ?_⟩
  intro ν hν 𝕜 inst f hf hc j
  have hi : Integrable (fun x => fderiv ℝ f x (coordinateVector j))
      (volume.restrict (Ω : Set (Domain d))) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (coordinateVector j))).integrableOn
  have hs : Integrable (fun x => f x * (ν j x : 𝕜)) (Trace.surfaceMeasure Ω) := by
    letI : IsFiniteMeasure (Trace.surfaceMeasure Ω) :=
      ⟨Trace.surfaceMeasure_univ_lt_top Ω hΩ (compact_frontier_of_bounded Ω hb)⟩
    apply (hf.continuous.integrable_of_hasCompactSupport hc).mul_bdd
    · exact (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).continuous.comp_aestronglyMeasurable (hν.1 j)
    · simpa only [RCLike.norm_ofReal, Real.norm_eq_abs] using hν.2.1 j
  refine ⟨hi, hs, ?_⟩
  have component (L : 𝕜 →L[ℝ] ℝ) :
      L (∫ x in (Ω : Set (Domain d)), fderiv ℝ f x (coordinateVector j)) =
        L (∫ x, f x * (ν j x : 𝕜) ∂Trace.surfaceMeasure Ω) := by
    rw [← L.integral_comp_comm hi, ← L.integral_comp_comm hs]
    have hr := (realFlux Ω hb hΩ hν (f := fun x => L (f x))
      (L.contDiff.comp hf) (hc.comp_left (map_zero L)) j).2.2
    have hd := hf.differentiable (by simp)
    have hm (x : Domain d) : L (f x * (ν j x : 𝕜)) = L (f x) * ν j x := by
      rw [mul_comm, ← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hm]
    simp_rw [ExpandedFA.PartIV.GreenFormulas.partial_clm_comp L f hd] at hr
    exact hr
  exact RCLike.ext (component RCLike.reCLM) (component RCLike.imCLM)

end NotesR057.D16.U1038
