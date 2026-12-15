import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedUltraIdentification

namespace Geo05

universe u v w

/-- Pointed approximation limits of a sequence of proper spaces are unique
among proper spaces up to basepoint-preserving isometry. -/
theorem exists_pointed_isometry_of_converges
    {X : ℕ → Type u} {Y : Type v} {Z : Type w}
    [∀ i, MetricSpace (X i)] [MetricSpace Y] [MetricSpace Z]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] [ProperSpace Z]
    {o : ∀ i, X i} {p : Y} {q : Z}
    (hY : PointedApproxConverges X Y o p) (hZ : PointedApproxConverges X Z o q) :
    ∃ e : Y ≃ᵢ Z, e p = q := by
  obtain ⟨ω, hω⟩ := existsFreeUltrafilter
  obtain ⟨eY, heY⟩ := exists_pointed_ultralimit_isometry ω hω hY
  obtain ⟨eZ, heZ⟩ := exists_pointed_ultralimit_isometry ω hω hZ
  refine ⟨eY.symm.trans eZ, ?_⟩
  rw [IsometryEquiv.trans_apply, ← heY, eY.symm_apply_apply]
  exact heZ

end Geo05
