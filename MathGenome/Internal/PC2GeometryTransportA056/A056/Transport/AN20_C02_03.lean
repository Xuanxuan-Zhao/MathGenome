import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTValueLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPlanRecovery

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace A056.OT

theorem marginalStability : Spec.marginalStability := by
  refine ⟨tightCouplings, couplingLimit, kantorovich_le_liminf, ?_⟩
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν a b hμ hν f c
  have hc : LowerSemicontinuous c :=
    (EReal.continuous_coe_iff.mpr f.continuous).lowerSemicontinuous
  have hl : ∀ z, ((-‖f‖ : ℝ) : EReal) ≤ c z :=
    fun z => EReal.coe_le_coe_iff.mpr (f.neg_norm_le_apply z)
  have hcost {q : ℕ → ProbabilityMeasure (X × Y)} {ρ : ProbabilityMeasure (X × Y)}
      (hq : Tendsto q atTop (𝓝 ρ)) :
      Tendsto (fun n => planCost c (q n)) atTop (𝓝 (planCost c ρ)) := by
    have he (σ : ProbabilityMeasure (X × Y)) :
        planCost c σ = (((∫ z, f z ∂(σ : Measure (X × Y))) : ℝ) : EReal) :=
      integral_real (f.integrable (σ : Measure (X × Y)))
    simp only [he]
    exact EReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq f)
  have hv : Tendsto (fun n => kantorovich c (μ n) (ν n)) atTop
      (𝓝 (kantorovich c a b)) := by
    apply tendsto_of_le_liminf_of_limsup_le (kantorovich_le_liminf hμ hν hc hl)
    obtain ⟨ρ, hρ, hmin⟩ := exists_optimalPlan a b hc hl
    obtain ⟨q, hq, hlim⟩ := planRecovery hμ hν hρ
    calc
      _ ≤ limsup (fun n => planCost c (q n)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n => iInf₂_le (q n) (hq n))
      _ = planCost c ρ := (hcost hlim).limsup_eq
      _ = _ := hmin
  refine ⟨hv, ?_⟩
  intro p hp φ hφ π hπ
  refine ⟨couplingLimit hμ hν p (fun n => (hp n).1) hφ hπ, ?_⟩
  exact tendsto_nhds_unique (hcost hπ)
    ((hv.comp hφ.tendsto_atTop).congr fun n => (hp (φ n)).2.symm)

end A056.OT
