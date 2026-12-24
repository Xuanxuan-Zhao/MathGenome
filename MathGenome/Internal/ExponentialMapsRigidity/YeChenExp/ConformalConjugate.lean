import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ConformalConjugate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beltrami
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.LocalHolomorphicInverse
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set MeasureTheory Filter

namespace YeChenExp

open Specs.YeChenExp.ConformalConjugate

open private fixes_marks_of_solution diagonal_domain from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beltrami
open private chartHomeomorph from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Transition
open private weak_gradient_mono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass

/-- Precomposing with a conformal coordinate pulls back the Beltrami equation. -/
private theorem solvesBeltramiOn_comp (e : OpenPartialHomeomorph ℂ ℂ) {u β : ℂ → ℂ}
    (he : D12Complex.ConformalOn e.source e)
    (he' : D12Complex.HolomorphicOn e.target e.symm)
    (hu : Continuous u) (hsol : SolvesBeltramiOn univ u β)
    (hinv : pullback e β =ᵐ[planeArea.restrict e.source] β) :
    SolvesBeltramiOn e.source (u ∘ e) β := by
  obtain ⟨dx, dy, hgrad, hβ⟩ := hsol
  have hsub : e.target ⊆ (univ : Set ℂ) := subset_univ _
  have hlocal : SolvesBeltramiOn e.target u β :=
    ⟨dx, dy, weak_gradient_mono e.open_target hsub hgrad,
      hβ.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))⟩
  have hid : D12Complex.HolomorphicOn univ (id : ℂ → ℂ) :=
    ⟨isOpen_univ, fun _ _ => differentiableAt_id⟩
  obtain ⟨dx', dy', hgrad', hβ'⟩ :=
    WeakCoordinates.weak_beltrami_transition e he.1 he' he.2 hid
      (fun z _ => by rw [deriv_id]; exact one_ne_zero)
      (fun _ _ => mem_univ _) hu.continuousOn hlocal
  exact ⟨dx', dy', hgrad', by
    filter_upwards [hβ', hinv] with z hz heq
    rwa [← heq]⟩

theorem conformal_conjugate : conformal_conjugate_type := by
  intro β k H U f hmeas hb hk hH hf hinv
  obtain ⟨G, hG, htransition⟩ := normalized_beltrami_transition β k hmeas hb hk
  obtain ⟨J, _, huniq⟩ := normalized_beltrami β k hmeas hb hk
  have hGH : G = H := (huniq G hG).trans (huniq H hH).symm
  subst G
  let F := chartMap H .finite .finite
  let E := chartHomeomorph H .finite .finite
  have hdom : chartMapDomain H .finite .finite = univ :=
    diagonal_domain H (fixes_marks_of_solution hH) .finite
  have hcont : Continuous F := by
    apply continuousOn_univ.mp
    have h := E.continuousOn
    change ContinuousOn F (chartMapDomain H .finite .finite) at h
    rwa [hdom] at h
  have hsol : SolvesBeltramiOn univ F β := by
    have h : SolvesBeltramiOn (chartMapDomain H .finite .finite) F β :=
      hH.2.2.2.2 .finite .finite
    rwa [hdom] at h
  have hUdom : U ⊆ E.source := by
    change U ⊆ chartMapDomain H .finite .finite
    rw [hdom]
    exact subset_univ _
  refine ⟨E.isOpen_image_of_subset_source hf.1.1 hUdom, ?_⟩
  rintro w ⟨z, hz, rfl⟩
  obtain ⟨V, W, g, hzV, _, hVU, hp, hreg, _⟩ :=
    D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse U f z hf.1 hz (hf.2 z hz)
  let e : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := f
      invFun := g
      source := V
      target := W
      map_source' := hp.2.2.1
      map_target' := hp.2.2.2.1
      left_inv' := hp.2.2.2.2.1
      right_inv' := hp.2.2.2.2.2
      open_source := hp.1.1
      open_target := hp.2.1.1
      continuousOn_toFun := fun a ha => (hp.1.2 a ha).continuousAt.continuousWithinAt
      continuousOn_invFun := fun a ha => (hp.2.1.2 a ha).continuousAt.continuousWithinAt }
  have hlocal : SolvesBeltramiOn V (F ∘ f) β :=
    solvesBeltramiOn_comp e ⟨hp.1, hreg⟩ hp.2.1 hcont hsol
      (hinv.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl)))
  have hvdom : V ⊆ chartMapDomain H .finite .finite := hVU.trans hUdom
  have hhol := htransition .finite .finite V (F ∘ f) hvdom
    (hcont.comp_continuousOn (fun a ha => (hp.1.2 a ha).continuousAt.continuousWithinAt))
    hlocal
  exact hhol.2 (F z) (mem_image_of_mem F hzV)

end YeChenExp
