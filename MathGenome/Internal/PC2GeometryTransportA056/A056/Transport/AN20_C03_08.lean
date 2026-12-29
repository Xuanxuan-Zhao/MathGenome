import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTAbsoluteCost
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTStrictPowerCost
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_01

open MeasureTheory Set A056.OT
namespace A056.Transport

private lemma absolute_planCost {μ ν : ProbabilityMeasure ℝ}
    (hm : HasFiniteMoment 1 μ) (hn : HasFiniteMoment 1 ν)
    {π : ProbabilityMeasure (ℝ × ℝ)} (hπ : π ∈ couplings μ ν) :
    planCost (powerCost 1) π =
      (((∫ z, |z.1 - z.2| ∂(π : Measure (ℝ × ℝ))) : ℝ) : EReal) := by
  unfold planCost powerCost
  rw [integral_real (couplingMoment le_rfl hm hn hπ)]
  simp only [Real.rpow_one, Real.dist_eq]

theorem monotoneRearrangement : MonotoneRearrangementSpec := by
  intro p hp μ ν
  let π : ProbabilityMeasure (ℝ × ℝ) :=
    ProbabilityMeasure.map (⟨uniform01, uniform01_probability⟩ : ProbabilityMeasure ℝ)
      (fun u => (quantile μ.law u, quantile ν.law u))
  have he : (π : Measure (ℝ × ℝ)) =
      uniform01.map (fun u => (quantile μ.law u, quantile ν.law u)) :=
    ProbabilityMeasure.toMeasure_map _
  have unique (hlt : 1 < p) (ρ : ProbabilityMeasure (ℝ × ℝ))
      (hρ : IsPowerOptimal μ ν ρ) : ρ = π := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [he]
    exact eq_quantile_joint μ.law ν.law ρ (strictPower_joint_cdf hlt μ ν ρ hρ)
  refine ⟨π, he, ?_, unique, ?_⟩
  · rcases hp.eq_or_lt with e | hlt
    · subst p
      have hπ : π ∈ couplings μ.law ν.law := by
        apply mem_couplings_iff.mpr
        rw [he]
        exact quantile_marginals μ.law ν.law
      have hm : HasFiniteMoment 1 μ.law := μ.property
      have hn : HasFiniteMoment 1 ν.law := ν.property
      refine ⟨hπ, le_antisymm ?_ (iInf₂_le π hπ)⟩
      refine le_iInf₂ fun ρ hρ => ?_
      rw [absolute_planCost hm hn hπ, absolute_planCost hm hn hρ, he,
        (absoluteCost_attained hm hn).2]
      exact EReal.coe_le_coe_iff.mpr (absoluteCost_lower hm hn hρ)
    · obtain ⟨ρ, hρ⟩ := exists_strictPowerOptimal hlt μ ν
      exact (unique hlt ρ hρ) ▸ hρ
  · intro hμ g hg T
    have ht : Measurable T := measurable_quantile_extension μ.law ν.law g hg
    obtain ⟨_, _, hmap, hgraph⟩ :=
      quantile_graph μ.law ν.law T (fun x hx => ite_eq_left hx)
    exact ⟨⟨ht, ProbabilityMeasure.toMeasure_injective hmap⟩, hgraph.trans he.symm⟩

end A056.Transport
