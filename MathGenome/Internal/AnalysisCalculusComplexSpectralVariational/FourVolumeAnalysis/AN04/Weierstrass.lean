import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Weierstrass
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.PositivePeriods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.WeierstrassPeriods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.WeierstrassEquations

namespace FourVolumeAnalysis.AN04.Weierstrass
open D12Complex.Ch22
open Specs.FourVolumeAnalysis.AN04.Weierstrass (properties)

private theorem positive (a b : ℂ) (ha : a ≠ 0) (hb : 0 < (b / a).im) :
    properties a b := by
  let L := WeierstrassSeries.periodPair ha hb
  refine ⟨WeierstrassSeries.series_representation a b ha hb,
    WeierstrassSeries.series_normal a b ha hb,
    WeierstrassSeries.meromorphic a b ha hb,
    (WeierstrassEquations.meromorphic_derivatives a b ha hb).1,
    ?_, ?_, ?_, ?_, WeierstrassPeriods.period_iff a b ha hb,
    WeierstrassEquations.absolute_convergence a b ha hb,
    WeierstrassEquations.first_equation a b ha hb⟩
  · intro z hz
    have h := L.analyticOnNhd_weierstrassP z hz
    exact ⟨h, h.deriv⟩
  · intro z hz
    have h := WeierstrassSeries.pole_order a b ha hb z hz
    refine ⟨WeierstrassSeries.principal_part a b ha hb z hz, h, ?_⟩
    exact meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num) h
  · intro z
    refine ⟨L.weierstrassP_neg z, ?_⟩
    change deriv L.weierstrassP (-z) = -deriv L.weierstrassP z
    rw [L.deriv_weierstrassP]
    exact L.derivWeierstrassP_neg z
  · intro z t ht
    refine ⟨L.weierstrassP_add_coe z ⟨t, ht⟩, ?_⟩
    change deriv L.weierstrassP (z + t) = deriv L.weierstrassP z
    rw [L.deriv_weierstrassP]
    exact L.derivWeierstrassP_add_coe z ⟨t, ht⟩

theorem elliptic_series : Specs.FourVolumeAnalysis.AN04.Weierstrass.elliptic_series := by
  intro a b h
  obtain ⟨c, _, ha, hc, he⟩ := PositivePeriods.orient a b h
  have hp := positive a c ha hc
  -- All three defining sums depend only on the submodule, including their index types.
  unfold properties Specs.D12Complex.Ch22.WeierstrassSeries.weierstrassP
    Specs.D12Complex.Ch22.WeierstrassEquations.g₂
    Specs.D12Complex.Ch22.WeierstrassEquations.g₃ at hp
  change Specs.D12Complex.Ch22.WeierstrassSeries.lattice a c =
    Specs.D12Complex.Ch22.WeierstrassSeries.lattice a b at he
  rw [he] at hp
  exact hp

end FourVolumeAnalysis.AN04.Weierstrass
