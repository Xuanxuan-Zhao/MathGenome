import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUData

open MeasureTheory ProbabilityTheory
noncomputable section
namespace A056.OT.OUData

variable {n : ℕ}

abbrev potential (κ : ℝ) (x : E n) := ouPotential κ x
abbrev variance := ouVariance
abbrev map (κ t : ℝ) (z : E n × E n) := ouMap κ t z
abbrev flow (κ t : ℝ) (μ : ProbabilityMeasure (E n)) := ouFlow κ t μ

theorem measurable_map {n : ℕ} (κ t : ℝ) : Measurable (ouMap (n := n) κ t) := by
  unfold ouMap
  fun_prop

theorem covariance (n : ℕ) : covarianceBilin (stdGaussian (E n)) = innerSL ℝ :=
  covarianceBilin_stdGaussian

theorem gaussian_zero : stdGaussian (E 0) = Measure.dirac 0 := by
  have h : (id : E 0 → E 0) = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  calc
    _ = (stdGaussian (E 0)).map id := Measure.map_id.symm
    _ = _ := by rw [h, Measure.map_const, measure_univ, one_smul]

end A056.OT.OUData
