import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeanoBox
import Mathlib.Analysis.Calculus.Deriv.Comp

open Set
namespace FourVolumes.EQ02
universe u v

theorem conservation_iff
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set E} {f : E → E} {H : E → F}
    (hD : IsOpen D) (hf : ContinuousOn f D)
    (_hu : TwoSidedLocalUniqueness (univ ×ˢ D) (fun _ => f)) (hH : ContDiffOn ℝ 1 H D) :
    (∀ y ∈ D, fderiv ℝ H y (f y) = 0) ↔
      ∀ I x, ClassicalSolution (univ ×ˢ D) (fun _ => f) I x →
        ∀ s ∈ I, ∀ t ∈ I, H (x s) = H (x t) := by
  have chain {I : Set ℝ} {x : ℝ → E}
      (hx : ClassicalSolution (univ ×ˢ D) (fun _ => f) I x) (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (H ∘ x) (fderiv ℝ H (x t) (f (x t))) I t := by
    have hy : x t ∈ D := (hx.2.1 t ht).2
    exact ((hH.differentiableOn one_ne_zero _ hy).differentiableAt (hD.mem_nhds hy)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hx.2.2.2.2 t ht)
  constructor
  · intro hz I x hx s hs t ht
    have hc : ClassicalSolution univ (fun _ _ => 0) I (H ∘ x) := by
      refine ⟨hx.1, fun _ _ => mem_univ _, hH.continuousOn.comp hx.2.2.1
        (fun a ha => (hx.2.1 a ha).2), continuousOn_const, fun a ha => ?_⟩
      simpa only [hz (x a) (hx.2.1 a ha).2] using chain hx a ha
    simpa using (hc.rebase ht).2.2.2.2.2 s hs
  intro conserved y hy
  have hi : ((0 : ℝ), y) ∈ interior (univ ×ˢ D) := by
    rw [(isOpen_univ.prod hD : IsOpen ((univ : Set ℝ) ×ˢ D)).interior_eq]
    exact ⟨trivial, hy⟩
  obtain ⟨r, hr, x, hx, h0, ex⟩ := peano_local (f := fun _ => f) hi
    (hf.comp continuousOn_snd (fun _ hp => hp.2))
  have hn := Icc_mem_nhds (show (0 : ℝ) - r < 0 by linarith) (show (0 : ℝ) < 0 + r by linarith)
  have hd := (chain hx 0 h0).hasDerivAt hn
  have he : H ∘ x =ᶠ[nhds (0 : ℝ)] fun _ => H (x 0) :=
    Filter.eventually_of_mem hn fun t ht => conserved _ _ hx t ht 0 h0
  rw [ex] at hd
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (H (x 0))).congr_of_eventuallyEq he)

end FourVolumes.EQ02
