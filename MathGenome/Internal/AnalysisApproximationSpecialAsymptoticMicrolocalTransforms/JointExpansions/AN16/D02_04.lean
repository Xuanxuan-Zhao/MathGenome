import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.D02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.D02_03

open JointExpansions.AN19 Metric Set
open scoped ContDiff
namespace JointExpansions.AN16.D02_04

variable {n : ℕ}

private lemma chartCompact (c : Direction n) {S : Set (Direction n)}
    (hs : IsCompact S) (hc : c ∉ S) : IsCompact (angularParam c ⁻¹' S) := by
  let e := stereographic (norm_eq_of_mem_sphere c)
  have hS : S ⊆ e.source := fun x hx (he : x = c) => hc (he ▸ hx)
  have he : angularParam c ⁻¹' S = e '' S := by
    ext x
    constructor
    · exact fun hx => ⟨e.symm x,hx,e.right_inv (Set.mem_univ x)⟩
    · rintro ⟨y,hy,rfl⟩
      change e.symm (e y) ∈ S
      rwa [e.left_inv (hS hy)]
  rw [he]
  exact hs.image_of_continuousOn (e.continuousOn.mono hS)

theorem uniformOfCompact {g : Direction n → ℝ → ℂ}
    (hs : smoothHyperplaneData g) (hc : uniformCompactHyperplane g) :
    uniformSchwartzHyperplane g := by
  obtain ⟨t,U,hcov,H⟩ := hs
  obtain ⟨r,hr,hg⟩ := hc
  refine ⟨t,U,hcov,fun c hct => ?_⟩
  obtain ⟨ho,hk,hp,hd⟩ := H c hct
  refine ⟨ho,hk,hp,hd,fun k N => ?_⟩
  obtain ⟨C,hC⟩ := ((chartCompact c hk hp).prod (isCompact_closedBall (0 : ℝ) r)).exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ k (hyperplaneChart g c)) (fun p h =>
      ((hd p.1 h.1 p.2).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  refine ⟨(1+r)^N * |C|, fun x hx y => ?_⟩
  by_cases hy : ‖y‖ ≤ r
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) N)
      ((hC (x,y) ⟨hx,by simpa [mem_closedBall] using hy⟩).trans (le_abs_self _))
      (norm_nonneg _) (by positivity)
  have sub : tsupport (hyperplaneChart g c) ⊆ {p | ‖p.2‖ ≤ r} := by
    apply closure_minimal _ (isClosed_le continuous_snd.norm continuous_const)
    intro p h
    exact le_of_not_gt fun hlt => h (hg _ _ (by simpa using hlt))
  have hz : iteratedFDeriv ℝ k (hyperplaneChart g c) (x,y) = 0 := by
    by_contra h
    exact hy (sub (support_iteratedFDeriv_subset (𝕜 := ℝ) k (show (x,y) ∈
      Function.support (iteratedFDeriv ℝ k (hyperplaneChart g c)) from h)))
  rw [hz, norm_zero, mul_zero]
  positivity

private lemma rapid (f : SchwartzMap (E n) ℂ) : RapidMollification.Rapid f := by
  refine ⟨f.continuous, fun k => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0))
    (k := k) (n := 0) le_rfl le_rfl f
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨_,h⟩

theorem compactRange : Expected.compactRange := by
  intro n hn g hs hc
  constructor
  · constructor
    · rintro ⟨f,⟨hd,hf,rfl⟩,_⟩
      exact NecessaryMoments.necessary hn (hf.toSchwartzMap hd)
    intro h
    obtain ⟨f,he,hu⟩ := (D02_01.schwartzRange hn g (uniformOfCompact hs hc)).2 h
    obtain ⟨r,_,hr⟩ := hc
    have sub := exteriorSupport hn (rapid f) r (by rw [← he]; exact hr)
    have hf : HasCompactSupport (⇑f) := by
      apply (isCompact_closedBall (0 : E n) r).of_isClosed_subset (isClosed_tsupport _)
      simpa only [closedBall, dist_zero_right] using sub
    refine ⟨⇑f,⟨f.smooth ⊤,hf,he⟩,?_⟩
    rintro u ⟨hd,hc',he'⟩
    exact congrArg (fun v : SchwartzMap (E n) ℂ => ⇑v) (hu (hc'.toSchwartzMap hd) he')
  intro f hd hf he K hk hz
  rw [he] at hz
  exact convexSupport hn (rapid (hf.toSchwartzMap hd)) hk hz

end JointExpansions.AN16.D02_04
