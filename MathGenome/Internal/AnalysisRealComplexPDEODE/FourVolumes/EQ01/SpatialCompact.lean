import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialCompact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletScale
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletResolvent
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.WeakMinors

namespace FourVolumes.EQ01.SpatialCompact
open VariationalNotes.Sobolev.WeakMinors
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

theorem compactEmbedding_of_injective {V H : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (i : V →L[ℝ] H) (hi : Function.Injective i) (hc : IsCompactOperator i) :
    Spec.CompactEmbedding i := by
  refine ⟨hi, hc, ?_⟩
  intro u v hu
  apply strong_of_weak_of_compact
  · exact fun f => hu (f.comp i)
  · have hk := IsCompactOperator.isCompact_closure_image_of_bounded
      (f := i.toLinearMap) hc (weak_convergence_bounded hu)
    rw [← Set.range_comp] at hk
    exact hk

/-- Rellich on the full Sobolev closure and its isometric gradient model
for the gradient norm. The transported inclusion recovers the same L² class. -/
theorem rellich : Spec.Rellich := by
  intro m Ω hΩ
  have hi := P201.DirichletResolvent.inclusion_injective Ω
  have hc := P201.DirichletResolvent.inclusion_compact m Ω hΩ
  obtain ⟨_, E, hE, hnorm, _⟩ := GradientNorm.gradientEquivalence
    (n := m + 1) (Nat.succ_pos m) ℝ Ω (P201.Dirichlet.lipschitz_isBounded Ω hΩ)
  refine ⟨compactEmbedding_of_injective _ hi hc, E, hE, hnorm, ?_⟩
  exact compactEmbedding_of_injective _ (hi.comp E.symm.injective)
    (hc.comp_clm E.symm.toContinuousLinearMap)

end FourVolumes.EQ01.SpatialCompact
