import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.SecantAddition
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.HalfPeriodValues
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.WeierstrassPeriods
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.LegendreLatticeShifts

open Filter
open scoped Topology
namespace Specs.JointExpansions.AN14
open Specs.D12Complex.Ch22
open WeierstrassSeries (weierstrassP lattice)

/-- The regular part at zero has vanishing constant coefficient. -/
def normalizedOrigin : Prop :=
  ∀ u v : ℂ, u ≠ 0 → 0 < (v / u).im →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      weierstrassP u v =ᶠ[𝓝[≠] 0] fun z => 1 / z ^ 2 + g z

/-- At every pair, both sides admit the same local analytic fraction.
The denominator has nonzero germ, and its nonvanishing locus avoids
poles and vertical secants. -/
def jointAddition : Prop :=
  ∀ u v : ℂ, u ≠ 0 → 0 < (v / u).im → ∀ p : ℂ × ℂ,
    ∃ N D : ℂ × ℂ → ℂ, AnalyticAt ℂ N p ∧ AnalyticAt ℂ D p ∧
      (∃ᶠ q in 𝓝 p, D q ≠ 0) ∧
      ∀ᶠ q in 𝓝 p, D q ≠ 0 →
        q.1 ∉ lattice u v ∧ q.2 ∉ lattice u v ∧ q.1 + q.2 ∉ lattice u v ∧
        weierstrassP u v q.1 ≠ weierstrassP u v q.2 ∧
        weierstrassP u v (q.1 + q.2) = N q / D q ∧
        SecantAddition.additionExpression u v q.1 q.2 = N q / D q

/-- Proposition 4.5, with the three branch values indexed by the halves
of u, v, u+v respectively. The factorization holds for every X. -/
def weierstrassData : Prop :=
  WeierstrassSeries.series_representation_type ∧
  WeierstrassSeries.series_normal_type ∧
  WeierstrassSeries.meromorphic_type ∧
  WeierstrassSeries.principal_part_type ∧ normalizedOrigin ∧
  WeierstrassPeriods.even_type ∧ WeierstrassPeriods.periodic_type ∧
  WeierstrassPeriods.period_iff_type ∧
  HalfPeriodValues.classes_type ∧ HalfPeriodValues.zeros_type ∧
  HalfPeriodValues.simple_zeros_type ∧ HalfPeriodValues.all_simple_zeros_type ∧
  HalfPeriodValues.distinct_values_type ∧
  WeierstrassEquations.absolute_convergence_type ∧
  WeierstrassEquations.first_equation_type ∧
  WeierstrassEquations.first_equation_germ_type ∧ HalfPeriodValues.factorization_type ∧
  ZetaSigmaConvergence.factor_two_type ∧ ZetaSigmaConvergence.zeta_normal_type ∧
  ZetaSigmaConvergence.sigma_normal_type ∧ ZetaSigmaConvergence.zeta_meromorphic_type ∧
  ZetaSigmaConvergence.sigma_entire_type ∧ ZetaSigmaConvergence.sigma_zero_iff_type ∧
  ZetaSigmaConvergence.zeta_derivative_type ∧ ZetaSigmaConvergence.sigma_logDeriv_type ∧
  ZetaSigmaConvergence.meromorphic_identities_type ∧
  ZetaSigmaQuasiperiods.zeta_quasiperiod_type ∧ LegendreLatticeShifts.legendre_relation_type ∧
  SecantAddition.addition_formula_type ∧ SecantAddition.meromorphic_identity_type ∧
  jointAddition

end Specs.JointExpansions.AN14
