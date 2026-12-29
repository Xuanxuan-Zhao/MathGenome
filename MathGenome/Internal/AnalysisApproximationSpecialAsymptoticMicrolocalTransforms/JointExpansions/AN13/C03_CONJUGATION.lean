import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_CONJUGATION
import MathGenome.Internal.PointSetTopology.D10Topology.Ch16.ConjugationNeeded

namespace JointExpansions.AN13

open D10Topology.Ch16.ConjugationNeeded

theorem circlePolynomialConjugation :
    (∀ c : ℂ, ContinuousMap.const Circle c ∈ polynomialAlgebra) ∧
    (∀ x y : Circle, x ≠ y → ∃ f ∈ polynomialAlgebra, f x ≠ f y) ∧
    Metric.infDist conjugateCoordinate (closure (polynomialAlgebra : Set C(Circle, ℂ))) = 1 := by
  refine ⟨contains_constants, separates_points, ?_⟩
  have hz : (0 : C(Circle, ℂ)) ∈ closure (polynomialAlgebra : Set C(Circle, ℂ)) :=
    subset_closure polynomialAlgebra.zero_mem
  have hclosed : IsClosed {g : C(Circle, ℂ) | 1 ≤ ‖conjugateCoordinate - g‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have hbound : (polynomialAlgebra : Set C(Circle, ℂ)) ⊆
      {g | 1 ≤ ‖conjugateCoordinate - g‖} := by
    intro g hg
    obtain ⟨p, rfl⟩ := (mem_polynomialAlgebra_iff g).mp hg
    exact conjugate_distance_ge_one p
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hz).trans ?_
    rw [dist_eq_norm, sub_zero]
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro z
    rw [conjugate_apply, Complex.norm_conj, Circle.norm_coe]
  · apply (Metric.le_infDist ⟨0, hz⟩).mpr
    intro g hg
    rw [dist_eq_norm]
    exact closure_minimal hbound hclosed hg

end JointExpansions.AN13
