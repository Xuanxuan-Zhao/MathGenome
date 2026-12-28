import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_09
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp

open Specs.D04.C03.HigherInterfaces.Model

open Filter Topology

namespace FourVolumeAnalysis.AN02

theorem second_chain_rule {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set F} {f : E → F} {g : F → G}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g V)
    (hm : Set.MapsTo f U V) :
    ContDiffOn ℝ 2 (g ∘ f) U ∧
    ∀ x ∈ U, ∀ u v : E,
      higherDifferential 2 (g ∘ f) x ![u, v] =
        higherDifferential 2 g (f x) ![fderiv ℝ f x u, fderiv ℝ f x v] +
          fderiv ℝ g (f x) (higherDifferential 2 f x ![u, v]) ∧
      (fderiv ℝ g (f x) = 0 →
        higherDifferential 2 (g ∘ f) x ![u, v] =
          higherDifferential 2 g (f x) ![fderiv ℝ f x u, fderiv ℝ f x v]) := by
  refine ⟨hg.comp hf hm, ?_⟩
  intro x hx u v
  have df := hf.differentiableOn (by decide)
  have dg := hg.differentiableOn (by decide)
  have dfx := df.differentiableAt (hU.mem_nhds hx)
  have ddf := ((hf.fderiv_of_isOpen (m := 1) hU (by decide)).differentiableOn
    one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have ddg := ((hg.fderiv_of_isOpen (m := 1) hV (by decide)).differentiableOn
    one_ne_zero).differentiableAt (hV.mem_nhds (hm hx))
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x]
      fun y => ((fderiv ℝ g ∘ f) y).comp (fderiv ℝ f y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_comp y (dg.differentiableAt (hV.mem_nhds (hm hy)))
      (df.differentiableAt (hU.mem_nhds hy))
  suffices h : higherDifferential 2 (g ∘ f) x ![u, v] =
      higherDifferential 2 g (f x) ![fderiv ℝ f x u, fderiv ℝ f x v] +
        fderiv ℝ g (f x) (higherDifferential 2 f x ![u, v]) from
    ⟨h, fun hz => by simpa [hz] using h⟩
  simp only [higherDifferential, iteratedFDeriv_two_apply]
  rw [he.fderiv_eq, fderiv_clm_comp (ddg.comp x dfx) ddf, fderiv_comp x ddg dfx]
  exact add_comm _ _

end FourVolumeAnalysis.AN02
