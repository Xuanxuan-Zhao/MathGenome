import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D03_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.NormalizedLinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

namespace FourVolumeAnalysis.AN02
open Metric Filter Topology

theorem derivativeCertificate
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X ≃L[ℝ] Y} {F : X → Y} {a : X} {r q : ℝ} {U : Set X} :
    0 < r → IsOpen U → closedBall a r ⊆ U → DifferentiableOn ℝ F U →
    q < 1 → (∀ x ∈ closedBall a r,
      ‖ContinuousLinearMap.id ℝ X - A.symm.toContinuousLinearMap.comp (fderiv ℝ F x)‖ ≤ q) →
    NormalizedOn A F (closedBall a r) q ∧
    (∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r,
      (1 - q) * ‖x - z‖ ≤ normalizedDist A (F x) (F z) ∧
      normalizedDist A (F x) (F z) ≤ (1 + q) * ‖x - z‖) ∧
    {y | normalizedDist A y (F a) ≤ (1 - q) * r} ⊆ F '' closedBall a r ∧
    IsOpen (F '' ball a r) ∧
    {y | normalizedDist A y (F a) < (1 - q) * r} ⊆ F '' ball a r ∧
    ∃ G : Y → X, (∀ S : Set X, S = closedBall a r ∨ S = ball a r →
      Set.MapsTo G (F '' S) S ∧ Set.InvOn G F S (F '' S) ∧
      ∀ y ∈ F '' S, ∀ w ∈ F '' S,
        ‖G y - G w‖ ≤ (1 - q)⁻¹ * normalizedDist A y w) ∧
      ∀ y ∈ F '' ball a r, ∃ e : X ≃L[ℝ] Y,
        e.toContinuousLinearMap = fderiv ℝ F (G y) ∧
        HasFDerivAt G e.symm.toContinuousLinearMap y ∧
        ∀ v : Y, ‖fderiv ℝ G y v‖ ≤ ‖A.symm v‖ / (1 - q) := by
  intro hr ho hsub hd hq hb
  have hF (x : X) (hx : x ∈ closedBall a r) : HasFDerivAt F (fderiv ℝ F x) x :=
    (hd.differentiableAt (ho.mem_nhds (hsub hx))).hasFDerivAt
  have hn : NormalizedOn A F (closedBall a r) q := by
    refine ⟨(norm_nonneg _).trans (hb a (mem_closedBall_self hr.le)), hq, ?_⟩
    intro x hx z hz
    have hcomp (u : X) (hu : u ∈ closedBall a r) :
        HasFDerivWithinAt (A.symm ∘ F)
          (A.symm.toContinuousLinearMap.comp (fderiv ℝ F u)) (closedBall a r) u :=
      (A.symm.toContinuousLinearMap.hasFDerivAt.comp u (hF u hu)).hasFDerivWithinAt
    rw [map_sub]
    exact (convex_closedBall a r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := ContinuousLinearMap.id ℝ X) hcomp
      (fun u hu => by rw [norm_sub_rev]; exact hb u hu) hz hx
  obtain ⟨hbounds, hc, hopen, hcover, G, hG⟩ := hn.inversionOnBall hr
  refine ⟨hn, hbounds, hc, hopen, hcover, G, hG, ?_⟩
  intro y hy
  obtain ⟨hm, hi, hl⟩ := hG (ball a r) (Or.inr rfl)
  have hx := ball_subset_closedBall (hm hy)
  obtain ⟨e, he, heval⟩ := normalizedLinear A _ (hb (G y) hx) hq
  have ht : ContinuousAt G y := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have c : Continuous (fun w => (1 - q)⁻¹ * normalizedDist A w y) :=
      continuous_const.mul (A.symm.continuous.comp (continuous_id.sub continuous_const)).norm
    refine squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _)
      ((hopen.eventually_mem hy).mono fun w hw => hl w hw y hy) ?_
    simpa [normalizedDist] using c.tendsto y
  have hdG : HasFDerivAt G e.symm.toContinuousLinearMap y :=
    HasFDerivAt.of_local_left_inverse (f' := e) ht
      (by rw [he]; exact hF _ hx)
      ((hopen.eventually_mem hy).mono fun _ hw => hi.2 hw)
  refine ⟨e, he, hdG, fun v => ?_⟩
  rw [hdG.fderiv]
  exact heval v

end FourVolumeAnalysis.AN02
