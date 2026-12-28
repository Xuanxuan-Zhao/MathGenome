import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C02_02
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.ResidueCoordinate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.InfinityResidue
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.ResidueComputation

namespace FourVolumeAnalysis.AN04.C02_02
open scoped Topology ENNReal
open _root_.D12Complex _root_.D12Complex.Residue _root_.D12Complex.Laurent

theorem residue_eq_circleIntegral :
    Specs.FourVolumeAnalysis.AN04.C02_02.residue_eq_circleIntegral_type :=
  D12Complex.Residue.residue_eq_circleIntegral

theorem residue_eq_laurentCoefficient :
    Specs.FourVolumeAnalysis.AN04.C02_02.residue_eq_laurentCoefficient_type :=
  D12Complex.Residue.residue_eq_laurentCoefficient

theorem exists_laurent_with_residue :
    Specs.FourVolumeAnalysis.AN04.C02_02.exists_laurent_with_residue_type :=
  D12Complex.Residue.exists_laurent_with_residue

theorem differentialResidue_differential :
    Specs.FourVolumeAnalysis.AN04.C02_02.differentialResidue_differential_type :=
  D12Complex.Residue.differentialResidue_differential

theorem residue_coordinate_invariant :
    Specs.FourVolumeAnalysis.AN04.C02_02.residue_coordinate_invariant_type :=
  D12Complex.ResidueCoordinate.residue_coordinate_invariant

theorem pullbackCoefficient_eq_deriv :
    Specs.FourVolumeAnalysis.AN04.C02_02.pullbackCoefficient_eq_deriv_type :=
  D12Complex.InfinityResidue.pullbackCoefficient_eq_deriv

theorem residueAtInfinity_eq_neg_laurentCoefficient :
    Specs.FourVolumeAnalysis.AN04.C02_02.residueAtInfinity_eq_neg_laurentCoefficient_type :=
  D12Complex.InfinityResidue.residueAtInfinity_eq_neg_laurentCoefficient

theorem exists_exterior_laurent_with_residue :
    Specs.FourVolumeAnalysis.AN04.C02_02.exists_exterior_laurent_with_residue_type :=
  D12Complex.InfinityResidue.exists_exterior_laurent_with_residue

theorem residue_biholomorphic :
    Specs.FourVolumeAnalysis.AN04.C02_02.residue_biholomorphic_type := by
  intro f φ ψ a b R U V hR hf h hb hφ
  apply residue_coordinate_invariant f φ a b R U hR hf h.1 hb hφ
  have hinv : ψ ∘ φ =ᶠ[𝓝 b] id :=
    Filter.Eventually.mono (h.1.1.mem_nhds hb) fun _ hz => h.2.2.2.2.1 hz
  have hd := ((h.2.1.2 _ (h.2.2.1 hb)).hasDerivAt.comp b
    (h.1.2 b hb).hasDerivAt).deriv
  rw [hinv.deriv_eq, deriv_id] at hd
  intro hz
  simp [hz] at hd

theorem residueAtInfinity_reciprocal :
    Specs.FourVolumeAnalysis.AN04.C02_02.residueAtInfinity_reciprocal_type := by
  intro f
  unfold InfinityResidue.residueAtInfinity
  congr 1
  funext w
  simp [InfinityResidue.pullbackCoefficient, reciprocalPullback, one_div, mul_comm]

theorem residue_pole_formula :
    Specs.FourVolumeAnalysis.AN04.C02_02.residue_pole_formula_type := by
  intro f h a m U hm ha hh heq
  rw [div_eq_mul_inv, mul_comm]
  apply ResidueComputation.residue_pole_formula f h a m U hm ha hh
  filter_upwards [heq, self_mem_nhdsWithin] with z hz hza
  have hn : (z - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
  rw [hz, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end FourVolumeAnalysis.AN04.C02_02
