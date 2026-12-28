import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_09
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Specs.D04.C03.HigherInterfaces.Model
open Filter Topology

namespace FourVolumeAnalysis.AN02

theorem chart_hessian {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set P} {U : Set E} {θ : P → E} {f : E → ℝ} {G : E → F}
    {u₀ : P} {a : E} {c : F} {ℓ : F →L[ℝ] ℝ}
    (hA : IsOpen A) (hU : IsOpen U) (ht : ContDiffOn ℝ 2 θ A)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 G U)
    (hm : Set.MapsTo θ A U) (hu : u₀ ∈ A) (ha : θ u₀ = a)
    (hc : ∀ u ∈ A, G (θ u) = c) (hl : fderiv ℝ f a = ℓ.comp (fderiv ℝ G a)) :
    fderiv ℝ (f ∘ θ) u₀ = 0 ∧
    ∀ s t : P, higherDifferential 2 (f ∘ θ) u₀ ![s, t] =
      higherDifferential 2 (fun x => f x - ℓ (G x)) a
        ![fderiv ℝ θ u₀ s, fderiv ℝ θ u₀ t] := by
  subst a
  let L := fun x => f x - ℓ (G x)
  have hL : ContDiffOn ℝ 2 L U := hf.sub (ℓ.contDiff.comp_contDiffOn hg)
  have hn := hU.mem_nhds (hm hu)
  have df := (hf.differentiableOn (by decide)).differentiableAt hn
  have dg := (hg.differentiableOn (by decide)).differentiableAt hn
  have dz : fderiv ℝ L (θ u₀) = 0 := by
    have dl := df.hasFDerivAt.sub (ℓ.hasFDerivAt.comp (θ u₀) dg.hasFDerivAt)
    exact dl.fderiv.trans (sub_eq_zero.mpr hl)
  have he : fderiv ℝ (f ∘ θ) =ᶠ[𝓝 u₀] fderiv ℝ (L ∘ θ) := by
    filter_upwards [hA.mem_nhds hu] with u h
    have eq : f ∘ θ =ᶠ[𝓝 u] fun y => (L ∘ θ) y + ℓ c := by
      filter_upwards [hA.mem_nhds h] with y hy
      simp [L, hc y hy]
    rw [eq.fderiv_eq, fderiv_add_const]
  constructor
  · have dt := (ht.differentiableOn (by decide)).differentiableAt (hA.mem_nhds hu)
    have dL := (hL.differentiableOn (by decide)).differentiableAt hn
    rw [he.eq_of_nhds, fderiv_comp u₀ dL dt, dz]
    rfl
  · intro s t
    refine Eq.trans ?_ (((second_chain_rule hA hU ht hL hm).2 u₀ hu s t).2 dz)
    simp only [higherDifferential, iteratedFDeriv_two_apply, he.fderiv_eq]

end FourVolumeAnalysis.AN02
