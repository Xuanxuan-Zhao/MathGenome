import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Thinning
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePartition
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBadGate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMixGate

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.Coding.Thinning

open OrdinaryV89 AffineCentreSpec AffineGroupsSpec ThinningSpec

theorem balancedPartitions : balancedPartitionsStatement :=
  AffinePartition.existsBalancedPartitions

theorem extraFactors : extraFactorsStatement :=
  AffinePartition.countOfDivisionGate

theorem pullGate : pullGateStatement :=
  AffinePartition.divisionGateMulLeGate

theorem averageEmpty : averageEmptyStatement :=
  AffineGroups.gateAverage_eq_zero_of_empty

theorem badCentres : badCentresStatement := by
  intro η hη hηsmall
  obtain ⟨Λ, hΛ, hbad⟩ := AffineBadGate.badGate η hη hηsmall
  refine ⟨Λ, hΛ, ?_⟩
  intro lambda hlam massConstant hmassConstant r hr readings partitions hgroups ε hε
  obtain ⟨δ, hδ, hbound⟩ := hbad lambda hlam massConstant hmassConstant r readings hr ε hε
  have hclose : ∀ᶠ Y in atTop,
      ∀ i, |reciprocalSum ((partitions Y).groups i) - beta lambda r| < δ :=
    eventually_all.mpr fun i => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hgroups i) δ hδ
  filter_upwards [hbound, hclose] with Y hY hcloseY
  intro T₀ hT₀
  exact hY T₀ hT₀ (partitions Y) hcloseY

theorem fixedObservable : fixedObservableStatement := by
  intro Ω mΩ model lambda hlam r hr readings partitions hgroups
  exact ⟨AffineMixGate.mixGate model lambda hlam r hr readings partitions hgroups,
    AffineMixGate.mixGateComplex model lambda hlam r hr readings partitions hgroups⟩

theorem varyingGate : varyingGateStatement := by
  intro Ω mΩ model lambda hlam r hr readings partitions hgroups c μ G error
  have hc : 0 < c := AffineGroups.gateConstant_pos lambda r hlam hr
  have hclt : c < 1 := by
    change (1 - Real.exp (- beta lambda r)) ^ (r * extraCount lambda) < 1
    have hh : 0 < extraCount lambda := by unfold extraCount; positivity
    have hbeta : 0 < beta lambda r := div_pos hlam (Nat.cast_pos.mpr (Nat.mul_pos hr hh))
    have hbase : 0 ≤ 1 - Real.exp (- beta lambda r) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hbeta.le))
    exact pow_lt_one₀ hbase (sub_lt_self _ (Real.exp_pos _)) (Nat.mul_ne_zero hr.ne' hh.ne')
  have hgate : ∀ Y, Measurable (G Y) ∧ ∀ x, G Y x ∈ Set.Icc (0 : ℝ) 1 ∧
      G Y x * G Y x = G Y x := by
    intro Y
    refine ⟨(AffineGroups.measurable_gate (partitions Y) readings).comp model.measurable_z, ?_⟩
    intro x
    change gate (partitions Y) readings (model.z x) ∈ Set.Icc (0 : ℝ) 1 ∧ _
    dsimp only [G, gate]
    split <;> norm_num
  let : IsProbabilityMeasure μ := model.probability ⟨1, by norm_num⟩
  have hmean : Tendsto (fun Y => ∫ x, G Y x ∂μ) atTop (𝓝 c) := by
    have h := (fixedObservable model lambda hlam r hr readings partitions hgroups).1
      (fun _ => (1 : ℝ)) aemeasurable_const ⟨1, Eventually.of_forall fun _ => by simp⟩
    simpa [c, μ, G] using h
  have herror : Tendsto error atTop (𝓝 (c * (1 - c))) := by
    rw [mul_sub, mul_one]
    refine (hmean.sub (hmean.const_mul c)).congr fun Y => ?_
    have hidem : (∫ x, G Y x * G Y x ∂μ) = ∫ x, G Y x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => ((hgate Y).2 x).2)
    change (∫ x, G Y x ∂μ) - c * (∫ x, G Y x ∂μ) =
      (∫ x, G Y x * G Y x ∂μ) - c * (∫ x, G Y x ∂μ)
    rw [hidem]
  exact ⟨⟨hc, hclt⟩, hgate, herror, fun hzero =>
    (mul_pos hc (sub_pos.mpr hclt)).ne' (tendsto_nhds_unique herror hzero)⟩

end ShiftLimits.Coding.Thinning
