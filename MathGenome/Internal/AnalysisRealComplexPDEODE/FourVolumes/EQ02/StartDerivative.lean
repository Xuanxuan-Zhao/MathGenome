import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.StartDerivative
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C03_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Canonical
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter D13Unified Metric
open scoped Topology
namespace FourVolumes.EQ02
universe u v
open private sliceUnique from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_07

theorem startDerivative : Specs.FourVolumes.EQ02.startDerivativeType.{u,v} := by
  intro E _ _ _ P _ _ _ F D hc hd t s ξ p h
  have hs : ((s,ξ),p) ∈ F.domain := h.1
  have cf : ContinuousOn (fun z : (ℝ × E) × P => F.eval z.1.1 z.1.2 z.2) F.domain := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact F.continuous_field.congr fun z => (Canonical.parameter_eval_mem F _ _ _ z.property).symm
  have hl := C01_05.derivativeBound _ _ F.isOpen_domain cf D hc hd
  obtain ⟨ho, cm, _, _, sol⟩ := C02_07.openDomain F hl
  let x := fun r => F.solutionCurve r ξ p
  let η := fun r => x r s
  have e : η s = ξ := (sol s ξ p hs).2.1.2
  have diag : (s, ((s,ξ),p)) ∈ solutionDomain F := ⟨hs,(sol s ξ p hs).2.1.1⟩
  let q := fun z : ℝ × ℝ => (z.1, ((z.2,ξ),p))
  have cq : Continuous q := by unfold q; fun_prop
  have near : ∀ᶠ z in 𝓝 (s,s), q z ∈ solutionDomain F :=
    cq.continuousAt.eventually (ho.eventually_mem diag)
  have cv : ContinuousOn (fun z : ℝ × ((ℝ × E) × P) =>
      solutionValue F z.1 z.2.1.1 z.2.1.2 z.2.2) (solutionDomain F) :=
    continuousOn_iff_continuous_domRestrict.mpr cm
  have cx : Tendsto (fun z : ℝ × ℝ => x z.2 z.1) (𝓝 (s,s)) (𝓝 ξ) := by
    have c := (cv _ diag).continuousAt (ho.mem_nhds diag)
    have d := c.tendsto.comp (cq.tendsto (s,s))
    change Tendsto _ _ (𝓝 (solutionValue F s s ξ p)) at d
    rw [(Canonical.parameter_eval F s ξ p s diag).1, show F.solutionCurve s ξ p s = ξ from e] at d
    apply d.congr'
    filter_upwards [near] with z hz
    exact (Canonical.parameter_eval F _ _ _ _ hz).1
  let v := F.eval s ξ p
  have ct : Tendsto (fun z : ℝ × ℝ => ((z.1,x z.2 z.1),p)) (𝓝 (s,s)) (𝓝 ((s,ξ),p)) :=
    (continuousAt_fst.tendsto.prodMk_nhds cx).prodMk_nhds tendsto_const_nhds
  have vel : Tendsto (fun z : ℝ × ℝ => F.eval z.1 (x z.2 z.1) p) (𝓝 (s,s)) (𝓝 v) :=
    ((cf _ hs).continuousAt (F.isOpen_domain.mem_nhds hs)).tendsto.comp ct
  have ret : HasDerivAt η (-v) s := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε he
    obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp
      (near.and (vel.eventually (ball_mem_nhds v he)))
    filter_upwards [ball_mem_nhds s hδ] with r hr
    have both (u) (hu : u ∈ ball s δ) := small (y := (u,r))
      (by rw [Prod.dist_eq]; exact max_lt hu hr)
    have sub : ball s δ ⊆ lifespan F r ξ p := fun u hu => (both u hu).1.2
    have base := sol r ξ p (both r hr).1.1
    have bound : ‖(x r s - s • v) - (x r r - r • v)‖ ≤ ε * ‖s-r‖ := by
      apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => x r u - u • v) (f' := fun u => F.eval u (x r u) p - v)
        _ _ (convex_ball s δ) hr (mem_ball_self hδ)
      · intro u hu
        have dv : HasDerivAt (fun w : ℝ => w • v) v u := by
          simpa using (hasDerivAt_id' u).smul_const v
        exact ((base.1.1.2.2.2.2 u (sub hu)).mono sub).sub dv.hasDerivWithinAt
      · intro u hu
        have a : dist (F.eval u (x r u) p) v < ε := (both u hu).2
        rw [dist_eq_norm] at a
        exact a.le
    change ‖x r s - η s - (r-s) • (-v)‖ ≤ ε * ‖r-s‖
    rw [e, smul_neg, sub_smul, ← norm_sub_rev s r]
    rw [show x r r = ξ from base.2.1.2] at bound
    convert bound using 2
    abel
  have dy := ((stateVariation F D hc hd).2 s ξ p hs).2 t h.2 |>.1
  have comp := dy.comp_hasDerivAt_of_eq s ret e.symm
  rw [map_neg] at comp
  apply comp.congr_of_eventuallyEq
  have nt : ∀ᶠ r in 𝓝 s, (t,((r,ξ),p)) ∈ solutionDomain F :=
    (show Continuous (fun r : ℝ => (t,((r,ξ),p))) by fun_prop).continuousAt.eventually
      (ho.eventually_mem h)
  have ns : ∀ᶠ r in 𝓝 s, (s,((r,ξ),p)) ∈ solutionDomain F :=
    (show Continuous (fun r : ℝ => (s,((r,ξ),p))) by fun_prop).continuousAt.eventually
      (ho.eventually_mem diag)
  filter_upwards [nt,ns] with r ht hr
  have m := (sol r ξ p hr.1).1
  have mem : ((s,η r),p) ∈ F.domain := m.1.2.1 s hr.2
  obtain ⟨_,_,_,_,_,_,ext,_,_⟩ :=
    Canonical.parameter_canonical F s (η r) p (sliceUnique F hl p) mem
  have same := ext _ _ ⟨m.1,hr.2,rfl⟩
  change solutionValue F t r ξ p = solutionValue F t s (η r) p
  rw [(Canonical.parameter_eval F _ _ _ _ ht).1,
    (Canonical.parameter_eval F s (η r) p t ⟨mem,same.1 ht.2⟩).1]
  exact (same.2 ht.2).symm

end FourVolumes.EQ02
