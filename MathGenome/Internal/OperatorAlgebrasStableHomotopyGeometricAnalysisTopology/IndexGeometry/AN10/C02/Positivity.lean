import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C02.Positivity

namespace IndexGeometry.AN10.C02.Positivity
open IndexGeometry.AN10.Star.Spec
open ExpandedFA.CStar
universe u

theorem unitalCriterion_conditional : Spec.unitalCriterion.{u} :=
  Conventions.positive_unital_identification

theorem selfAdjointSquare_conditional : Spec.selfAdjointSquare.{u} :=
  OrderNormMonotonicity.selfAdjoint_square_characterization

theorem starSquare_conditional : Spec.starSquare.{u} :=
  OrderNormMonotonicity.star_square_characterization

theorem positiveCone_conditional : Spec.positiveCone.{u} :=
  OrderNormMonotonicity.closed_proper_convex_cone

theorem uniqueRoot_conditional : Spec.uniqueRoot.{u} :=
  OrderNormMonotonicity.unique_positive_square_root

theorem conjugation_conditional : Spec.conjugation.{u} := by
  intro A _ b c x h
  change Positive A (c - b) at h
  obtain ⟨y, hy⟩ := (starSquare_conditional A (c - b)).mp h
  change Positive A (star x * c * x - star x * b * x)
  apply (starSquare_conditional A _).mpr
  refine ⟨y * x, ?_⟩
  rw [← sub_mul, ← mul_sub, hy, star_mul]
  simp only [mul_assoc]

theorem normMonotone_conditional : Spec.normMonotone.{u} := by
  intro A _ b c hb hbc
  change Positive A (b - 0) at hb
  rw [sub_zero] at hb
  exact OrderNormMonotonicity.order_norm_monotonicity A b c hb hbc

theorem quadraticCriterion_conditional : Spec.quadraticCriterion.{u} :=
  OrderNormMonotonicity.operator_quadratic_characterization

end IndexGeometry.AN10.C02.Positivity

universe v8_closure_546bca40e9cb3e30_u0
theorem _root_.«IndexGeometry».«AN10».«C02».«Positivity».«conjugation» : _root_.«IndexGeometry».«AN10».«C02».«Positivity».«Spec».«conjugation».{v8_closure_546bca40e9cb3e30_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Positivity».«conjugation_conditional».{v8_closure_546bca40e9cb3e30_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Positivity».«normMonotone» : _root_.«IndexGeometry».«AN10».«C02».«Positivity».«Spec».«normMonotone».{v8_closure_546bca40e9cb3e30_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Positivity».«normMonotone_conditional».{v8_closure_546bca40e9cb3e30_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Positivity».«positiveCone» : _root_.«IndexGeometry».«AN10».«C02».«Positivity».«Spec».«positiveCone».{v8_closure_546bca40e9cb3e30_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Positivity».«positiveCone_conditional».{v8_closure_546bca40e9cb3e30_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Positivity».«quadraticCriterion» : _root_.«IndexGeometry».«AN10».«C02».«Positivity».«Spec».«quadraticCriterion».{v8_closure_546bca40e9cb3e30_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Positivity».«quadraticCriterion_conditional».{v8_closure_546bca40e9cb3e30_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Positivity».«selfAdjointSquare» : _root_.«IndexGeometry».«AN10».«C02».«Positivity».«Spec».«selfAdjointSquare».{v8_closure_546bca40e9cb3e30_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Positivity».«selfAdjointSquare_conditional».{v8_closure_546bca40e9cb3e30_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Positivity».«starSquare» : _root_.«IndexGeometry».«AN10».«C02».«Positivity».«Spec».«starSquare».{v8_closure_546bca40e9cb3e30_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Positivity».«starSquare_conditional».{v8_closure_546bca40e9cb3e30_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Positivity».«uniqueRoot» : _root_.«IndexGeometry».«AN10».«C02».«Positivity».«Spec».«uniqueRoot».{v8_closure_546bca40e9cb3e30_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Positivity».«uniqueRoot_conditional».{v8_closure_546bca40e9cb3e30_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Positivity».«unitalCriterion» : _root_.«IndexGeometry».«AN10».«C02».«Positivity».«Spec».«unitalCriterion».{v8_closure_546bca40e9cb3e30_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Positivity».«unitalCriterion_conditional».{v8_closure_546bca40e9cb3e30_u0}
