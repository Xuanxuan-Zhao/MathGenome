import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Leveldefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.DegreeDefs

noncomputable section

namespace YeChenII

@[inherit_doc HistorySpec.IsHistorySystem]
abbrev IsHistorySystem : HistorySpec.IsHistorySystem_type := @HistorySpec.IsHistorySystem

@[inherit_doc HistorySpec.historyLevel]
abbrev historyLevel : HistorySpec.historyLevel_type := @HistorySpec.historyLevel

@[inherit_doc HistorySpec.BackwardHistory]
abbrev BackwardHistory : HistorySpec.BackwardHistory_type := @HistorySpec.BackwardHistory

@[inherit_doc HistorySpec.HistoryCriticalPoint]
abbrev HistoryCriticalPoint : HistorySpec.HistoryCriticalPoint_type :=
  @HistorySpec.HistoryCriticalPoint

abbrev HistoryCutoffs : HistorySpec.HistoryCutoffs_type := @HistorySpec.HistoryCutoffs

abbrev HistoryUnits : HistorySpec.HistoryUnits_type := @HistorySpec.HistoryUnits

@[inherit_doc HistorySpec.shiftHistoryCutoffs]
abbrev shiftHistoryCutoffs : HistorySpec.shiftHistoryCutoffs_type :=
  @HistorySpec.shiftHistoryCutoffs

abbrev historyRadius : HistorySpec.historyQuantity_type := @HistorySpec.historyRadius

@[inherit_doc HistorySpec.historyWidth]
abbrev historyWidth : HistorySpec.historyQuantity_type := @HistorySpec.historyWidth

@[inherit_doc HistorySpec.historyInverseScale]
abbrev historyInverseScale : HistorySpec.historyQuantity_type := @HistorySpec.historyInverseScale

abbrev historyDistance : HistorySpec.historyQuantity_type := @HistorySpec.historyDistance

@[inherit_doc HistorySpec.HasHistoryClearance]
abbrev HasHistoryClearance : HistorySpec.HasHistoryClearance_type :=
  @HistorySpec.HasHistoryClearance

@[inherit_doc HistorySpec.IsHistoryInverseBranch]
abbrev IsHistoryInverseBranch : HistorySpec.IsHistoryInverseBranch_type :=
  @HistorySpec.IsHistoryInverseBranch

open DiskSpec (S sphereSphericalDeriv sphereFinite infinityChart sphericalDensity)
open D12Complex.SphericalDerivative (sphericalDeriv_scalar sphericalDeriv_pole scalarDensity)

private theorem sphereSphericalDeriv_id (p : S) : sphereSphericalDeriv id p = 1 := by
  classical
  rcases D12Complex.sphere_eq_infty_or_finite p with rfl | ⟨z, rfl⟩
  · rw [DiskSpec.sphereSphericalDeriv, ite_eq_left rfl]
    change D12Complex.SphericalDerivative.sphericalDeriv D12Complex.infinityParametrization 0 /
      sphericalDensity 0 = 1
    rw [sphericalDeriv_pole _ _ D12Complex.infinityParametrization_zero]
    have hcoord (w : ℂ) :
        D12Complex.infinityCoordinate (D12Complex.infinityParametrization w) = w :=
      infinityChart.right_inv (Set.mem_univ w)
    simp [hcoord, sphericalDensity]
  · have hz : D12Complex.sphereFinite z ≠ DiskSpec.sphereInfty := OnePoint.coe_ne_infty z
    rw [DiskSpec.sphereSphericalDeriv, ite_eq_right hz]
    change D12Complex.SphericalDerivative.sphericalDeriv (sphereFinite ∘ id) z /
      sphericalDensity z = 1
    rw [sphericalDeriv_scalar]
    have hden : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
    simp [scalarDensity, sphericalDensity, hden]

theorem historyWidth_zero : HistorySpec.historyWidth_zero_type := by
  intro d N f U h
  change historyRadius h 0 * sphereSphericalDeriv id (h.mark 0) = historyRadius h 0
  rw [sphereSphericalDeriv_id, mul_one]

theorem shiftHistoryCutoffs_nat : HistorySpec.shiftHistoryCutoffs_nat_type := by
  intro d f m c j k hc
  constructor
  · change m c - (j : ℕ∞) = ((k - j : ℕ) : ℕ∞)
    rw [hc, ENat.natCast_sub]
  · omega

theorem shiftHistoryCutoffs_top : HistorySpec.shiftHistoryCutoffs_top_type := by
  intro d f m c j hc
  change m c - (j : ℕ∞) = ⊤
  rw [hc, ENat.top_sub_natCast]

end YeChenII
