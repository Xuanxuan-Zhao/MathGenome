import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.LegendreLatticeShifts

namespace Specs.FourVolumeAnalysis.AN04.Quasiperiods
open Specs.D12Complex.Ch22
open ZetaSigmaConvergence

/-- AN04 §7.4. The shared zeta and sigma definitions use the nonzero
integer span, with the origin term and factor displayed separately.
Normal convergence uses summable majorants on compact sets. -/
def series : Prop :=
  factor_two_type ∧ zeta_normal_type ∧ zeta_locallyUniform_type ∧
  sigma_normal_type ∧ sigma_locallyUniform_type ∧
  zeta_holomorphic_type ∧ zeta_meromorphic_type ∧ zeta_principal_part_type ∧
  sigma_entire_type ∧ sigma_zero_iff_type ∧ sigma_simple_zero_type ∧
  zeta_derivative_type ∧ sigma_logDeriv_type ∧ meromorphic_identities_type

/-- The same eta function (twice zeta at the half-period) occurs in
both generator laws and in Legendre's relation. -/
def translations : Prop :=
  (∀ a b : ℂ, a ≠ 0 → 0 < (b / a).im →
    ∀ t ∈ ({a, b} : Set ℂ), ∀ z ∉ lattice a b,
      zeta a b (z + t) = zeta a b z + ZetaSigmaQuasiperiods.eta a b t) ∧
  ZetaSigmaQuasiperiods.zeta_quasiperiod_type ∧
  ZetaSigmaQuasiperiods.sigma_quasiperiod_type ∧
  LegendreLatticeShifts.legendre_relation_type

end Specs.FourVolumeAnalysis.AN04.Quasiperiods
