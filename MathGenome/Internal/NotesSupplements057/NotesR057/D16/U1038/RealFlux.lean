import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1038.RealFlux
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1038.Graph
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1038.Surface

open Set TopologicalSpace MeasureTheory
open ExpandedFA.Distributions ExpandedFA.Sobolev ExpandedFA.SmoothBoundaryDivergence

namespace NotesR057.D16.U1038

/-- R057-D16-1038. Real coordinate flux on bounded C¹ domains.
The graph base in dimension one is the zero-dimensional point space. -/
theorem realFlux {d : ℕ} (Ω : Opens (Domain d))
    (hb : Bornology.IsBounded (Ω : Set (Domain d))) (hΩ : C1Extension.IsC1Domain Ω)
    {ν : Fin d → Domain d → ℝ} (hν : IsC1OutwardNormal Ω ν)
    {f : Domain d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (j : Fin d) :
    IntegrableOn (fun x => fderiv ℝ f x (coordinateVector j)) (Ω : Set (Domain d)) ∧
    Integrable (fun x => f x * ν j x) (Trace.surfaceMeasure Ω) ∧
    (∫ x in (Ω : Set (Domain d)), fderiv ℝ f x (coordinateVector j)) =
      ∫ x, f x * ν j x ∂Trace.surfaceMeasure Ω := by
  refine ⟨integrableOn_coordinate_derivative Ω hf hc j,
    integrable_boundary_product Ω hb hΩ hf.continuous hc (hν.1 j) (hν.2.1 j), ?_⟩
  apply coordinate_divergence_of_boundary_local Ω hb hΩ ν hν.1 hν.2.1 j ?_ hf hc
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    intro x hx
    obtain ⟨U, r, hxU, hr, hz, hin, hpos, _⟩ := hν.2.2 x hx
    obtain ⟨i, g, σ, W, hxW, _, hg, _, hσ, hs, hfront⟩ :=
      NotesR057.D16.U1038.coordinate_boundary_graph_patch Ω U hxU hr hz hin hpos
    refine ⟨W, hxW, ?_⟩
    intro F hF hFc hW
    have h1 : ContDiff ℝ 1 F := hF.of_le (by simp)
    have he := insertCoordinate_preserves_volume i
    obtain ⟨hv, hh⟩ := graphFlux Ω W i hg hν σ hσ hs hfront hF.continuous hW
    refine i.succAboveCases ?_ (fun k => ?_) j
    · rw [hv, local_signed_vertical_coordinate_graph_flux i he Ω W hg hσ hs h1 hFc hW,
        integral_mul_const, mul_comm]
    · rw [hh k, local_signed_horizontal_coordinate_graph_flux i he Ω W hg hσ hs h1 hFc hW k,
        ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)

end NotesR057.D16.U1038
