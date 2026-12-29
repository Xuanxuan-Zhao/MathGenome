import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ConvexHull
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Hull
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace FourVolumes.AN05.ConvexHull

/-- The exponential tests extend to the ambient closure of the hull.
Separation from the open domain then excludes every exterior point. -/
theorem closureHullSubset {n : ℕ} {D K : Set (Cn n)}
    (hD : IsDomain D) (hv : Convex ℝ D) (hs : K ⊆ D) (hne : K.Nonempty)
    (hc : IsCompact K) : closure (holomorphicHull D K) ⊆ D := by
  intro x hx
  by_contra he
  obtain ⟨L, hL⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) hv hD.1 he
  let f : Cn n → ℂ := fun z => Complex.exp (L z)
  have hf : Differentiable ℂ f := L.differentiable.cexp
  have hh := (holomorphicIff (f := f) hD.1).2 hf.differentiableOn
  obtain ⟨y, hy, hm⟩ := Hull.exists_norm_maximizer hs hne hc hh
  have hbound : holomorphicHull D K ⊆ {z | ‖f z‖ ≤ ‖f y‖} := by
    intro z hz
    exact (hz.2 f hh).trans_eq hm
  have hxy : ‖f x‖ ≤ ‖f y‖ :=
    closure_minimal hbound (isClosed_le hf.continuous.norm continuous_const) hx
  simp only [f, Complex.norm_exp, Real.exp_le_exp] at hxy
  exact (hL y (hs hy)).not_ge hxy

theorem convexDomainHolomorphicallyConvex {n : ℕ} {D : Set (Cn n)}
    (hD : IsDomain D) (hv : Convex ℝ D) : IsHolomorphicallyConvex D := by
  refine ⟨hD, fun K hs hne hc => ?_⟩
  have hclosed : IsClosed (holomorphicHull D K) := by
    obtain ⟨T, hT, ht⟩ := isClosed_induced_iff.mp (Hull.hullRelativelyClosed hD hs hne hc)
    have heq : ∀ x ∈ D, x ∈ T ↔ x ∈ holomorphicHull D K := by
      intro x hx
      exact Set.ext_iff.mp ht ⟨x, hx⟩
    apply isClosed_of_closure_subset
    intro x hx
    apply (heq x (closureHullSubset hD hv hs hne hc hx)).mp
    exact closure_minimal (fun y hy => (heq y hy.1).mpr hy) hT hx
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, Hull.hullBounded hD hs hne hc⟩

end FourVolumes.AN05.ConvexHull
