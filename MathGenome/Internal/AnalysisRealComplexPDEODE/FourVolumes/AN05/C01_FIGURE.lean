import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_FIGURE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ParamCircle
import Mathlib.Analysis.Complex.CauchyIntegral

open Set Metric Complex Real Filter
open scoped Topology
namespace FourVolumes.AN05
variable {m : ℕ} {U V : Set (Cn m)} {r R : ℝ} {f : Cn m × ℂ → ℂ}

/-- The product convention agrees with local power series in any linear coordinates. -/
theorem productHolomorphicIff {n : ℕ} (e : Cn n ≃L[ℂ] (Cn m × ℂ))
    {S : Set (Cn m × ℂ)} (hs : IsOpen S) :
    HolomorphicOn (f ∘ e) (e ⁻¹' S) ↔ DifferentiableOn ℂ f S := by
  rw [holomorphicIff (hs.preimage e.continuous)]
  constructor
  · intro h
    have H := h.comp e.symm.differentiable.differentiableOn
      (show MapsTo e.symm S (e ⁻¹' S) by intro x hx; simpa using hx)
    simpa [Function.comp_def] using H
  · exact fun h => h.comp e.differentiable.differentiableOn (mapsTo_preimage e S)

private lemma sliceHolo (hu : IsOpen U) {S : Set (Cn m × ℂ)}
    (hf : DifferentiableOn ℂ f S) {w : ℂ} (hw : ∀ z ∈ U, (z,w) ∈ S) :
    HolomorphicOn (fun z => f (z,w)) U :=
  (holomorphicIff hu).mpr (hf.comp
    (differentiable_id.prodMk (differentiable_const w)).differentiableOn hw)

theorem hartogsFigure :
  ∀ {m : ℕ} {U V : Set (Cn m)} {r R : ℝ} {f : Cn m × ℂ → ℂ},
    IsDomain U → V ⊆ U → V.Nonempty → IsOpen V → 0 < r → r < R →
    let S := (U ×ˢ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}) ∪ (V ×ˢ ball (0 : ℂ) R)
    DifferentiableOn ℂ f S →
    ∃ g : Cn m × ℂ → ℂ, DifferentiableOn ℂ g (U ×ˢ ball (0 : ℂ) R) ∧
      EqOn g f S ∧ ∀ h : Cn m × ℂ → ℂ, DifferentiableOn ℂ h (U ×ˢ ball (0 : ℂ) R) →
        EqOn h f S → EqOn h g (U ×ˢ ball (0 : ℂ) R) := by
  intro m U V r R f hu sub ne hv hr hR S hf
  have hs : IsOpen S :=
    (hu.1.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))).union (hv.prod isOpen_ball)
  let T := fun ρ : ℝ => fun p : Cn m × ℂ => (2 * π * I : ℂ)⁻¹ *
    (∮ z in C(0, ρ), f (p.1,z) / (z - p.2))
  have hd {ρ : ℝ} (hρ : ρ ∈ Ioo r R) :
      DifferentiableOn ℂ (T ρ) (U ×ˢ ball (0 : ℂ) ρ) := by
    refine cauchyTransformHolomorphic hu.1 hs (hr.trans hρ.1) ?_ hf
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    have he : ‖w‖ = ρ := by simpa using mem_sphere.mp hw
    exact Or.inl ⟨hx, ⟨hρ.1.trans_eq he.symm, he.trans_lt hρ.2⟩⟩
  have agreeV {ρ : ℝ} (hρ : ρ ∈ Ioo r R) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ)
      {x : Cn m} (hx : x ∈ V) : T ρ (x,w) = f (x,w) := by
    have d : DifferentiableOn ℂ (fun z => f (x,z)) (closure (ball (0 : ℂ) ρ)) := by
      refine hf.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn ?_
      intro z hz
      exact Or.inr ⟨hx, mem_ball.mpr ((mem_closedBall.mp
        (closure_ball_subset_closedBall hz)).trans_lt hρ.2)⟩
    simpa only [T, smul_eq_mul, div_eq_inv_mul] using
      d.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  have slice {ρ : ℝ} (hρ : ρ ∈ Ioo r R) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) :
      HolomorphicOn (fun x => T ρ (x,w)) U :=
    sliceHolo hu.1 (hd hρ) (fun _ hx => ⟨hx, hw⟩)
  let a := fun w : ℂ => (max r (dist w 0) + R) / 2
  have ha {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
      a w ∈ Ioo r R ∧ w ∈ ball (0 : ℂ) (a w) := by
    have h := max_lt hR (mem_ball.mp hw)
    have l := left_lt_add_div_two.mpr h
    exact ⟨⟨(le_max_left _ _).trans_lt l, add_div_two_lt_right.mpr h⟩,
      mem_ball.mpr ((le_max_right _ _).trans_lt l)⟩
  let g := fun p : Cn m × ℂ => T (a p.2) p
  have gs {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
      HolomorphicOn (fun x => g (x,w)) U := slice (ha hw).1 (ha hw).2
  have gv {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) {x} (hx : x ∈ V) :
      g (x,w) = f (x,w) := agreeV (ha hw).1 (ha hw).2 hx
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro ⟨x,w⟩ ⟨hx,hw⟩
    obtain ⟨hρ,hw'⟩ := ha hw
    have hn := (hu.1.prod isOpen_ball).mem_nhds
      (show (x,w) ∈ U ×ˢ ball (0 : ℂ) (a w) from ⟨hx,hw'⟩)
    apply DifferentiableAt.differentiableWithinAt
    apply ((hd hρ).differentiableAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with p hp
    have hR' := ball_subset_ball hρ.2.le hp.2
    exact identityOnDomain hu.1 hu.2 (gs hR') (slice hρ hp.2) hv ne sub
      (fun _ hz => (gv hR' hz).trans (agreeV hρ hp.2 hz).symm) hp.1
  · rintro ⟨x,w⟩ (⟨hx,hw⟩ | ⟨hx,hw⟩)
    · have hb : w ∈ ball (0 : ℂ) R := mem_ball.mpr (by rw [dist_zero_right]; exact hw.2)
      exact identityOnDomain hu.1 hu.2 (gs hb)
        (sliceHolo hu.1 hf (w := w) (fun _ hz => Or.inl ⟨hz,hw⟩)) hv ne sub
        (fun _ hz => gv hb hz) hx
    · exact gv hw hx
  · rintro h dh eh ⟨x,w⟩ ⟨hx,hw⟩
    exact identityOnDomain hu.1 hu.2
      (sliceHolo hu.1 dh (w := w) (fun _ hz => ⟨hz,hw⟩)) (gs hw) hv ne sub
      (fun z hz => (eh (show (z,w) ∈ S from Or.inr ⟨hz,hw⟩)).trans (gv hw hz).symm) hx

end FourVolumes.AN05
