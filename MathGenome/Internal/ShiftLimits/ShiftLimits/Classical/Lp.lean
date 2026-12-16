import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Lp
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLp
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApComplete

open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Topology

namespace ShiftLimits.Classical.Lp

theorem aeIdentification : Specs.ShiftLimits.Classical.Lp.aeIdentification :=
  OrdinaryV89.ApLp.aeIdentification

theorem young : Specs.ShiftLimits.Classical.Lp.young :=
  OrdinaryV89.ApLp.young

theorem holder : Specs.ShiftLimits.Classical.Lp.holder :=
  OrdinaryV89.ApLp.holder

theorem holderReal : Specs.ShiftLimits.Classical.Lp.holderReal := by
  intro Ω _ μ E F _ _ f g p q hpq hf hg
  exact holder hpq.ennrealOfReal hf hg

theorem cauchySchwarz : Specs.ShiftLimits.Classical.Lp.cauchySchwarz :=
  OrdinaryV89.ApLp.cauchySchwarz

theorem minkowski : Specs.ShiftLimits.Classical.Lp.minkowski :=
  OrdinaryV89.ApLp.minkowski

theorem normZero : Specs.ShiftLimits.Classical.Lp.normZero :=
  OrdinaryV89.ApLp.normZero

theorem supportingLine : Specs.ShiftLimits.Classical.Lp.supportingLine :=
  OrdinaryV89.ApLp.supportingLine

theorem jensen : Specs.ShiftLimits.Classical.Lp.jensen :=
  OrdinaryV89.ApLp.jensen

theorem jensenBoundary : Specs.ShiftLimits.Classical.Lp.jensenBoundary :=
  OrdinaryV89.ApLp.jensenBoundary

theorem finiteJensen : Specs.ShiftLimits.Classical.Lp.finiteJensen :=
  OrdinaryV89.ApLp.finiteJensen

theorem markov : Specs.ShiftLimits.Classical.Lp.markov := by
  intro Ω _ μ _ Y a ha hY hYi
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm]
  exact OrdinaryV89.ApLp.markov ha hY hYi

theorem markovExtended : Specs.ShiftLimits.Classical.Lp.markovExtended := by
  intro Ω _ μ _ Y a ha _ hY
  have ha' : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha
  have hevent : {x | ENNReal.ofReal a ≤ ENNReal.ofReal (Y x)} = {x | a ≤ Y x} := by
    ext x
    simp [ENNReal.ofReal_le_ofReal_iff', ha.not_ge]
  rw [← hevent]
  apply (ENNReal.le_div_iff_mul_le (Or.inl ha'.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact OrdinaryV89.ApLp.markovExtended (a := a.toNNReal)
    (Real.toNNReal_pos.mpr ha) hY.ennreal_ofReal

theorem lpComplete : Specs.ShiftLimits.Classical.Lp.lpComplete :=
  OrdinaryV89.ApComplete.lpComplete

theorem lpFinite : Specs.ShiftLimits.Classical.Lp.lpFinite := by
  intro X E _ _ _ μ p _ hp f hf
  obtain ⟨σ, g, hσ, hdiff, hlimit, hseries, htailMem, htailLimit⟩ :=
    OrdinaryV89.ApComplete.lpFinite μ p hp f hf
  refine ⟨σ, g, hσ, hdiff, hlimit, hseries, ?_, htailMem, htailLimit⟩
  filter_upwards [hseries] with x hx
  have hsum : HasSum (fun j => f (σ (j + 1)) x - f (σ j) x) (g x - f (σ 0) x) := by
    simpa using hx.2 0
  have htelescope (n : ℕ) :
      (∑ j ∈ Finset.range n, (f (σ (j + 1)) x - f (σ j) x)) =
        f (σ n) x - f (σ 0) x :=
    Finset.sum_range_sub (fun j => f (σ j) x) n
  simpa only [htelescope, sub_add_cancel] using hsum.tendsto_sum_nat.add_const (f (σ 0) x)

theorem lpInfinity : Specs.ShiftLimits.Classical.Lp.lpInfinity :=
  OrdinaryV89.ApComplete.lpInfinity

theorem hilbertCompletion : Specs.ShiftLimits.Classical.Lp.hilbertCompletion :=
  OrdinaryV89.ApComplete.hilbertCompletion

theorem hilbertRepresentatives : Specs.ShiftLimits.Classical.Lp.hilbertRepresentatives :=
  OrdinaryV89.ApComplete.hilbertRepresentatives

theorem hilbertInnerLimit : Specs.ShiftLimits.Classical.Lp.hilbertInnerLimit :=
  OrdinaryV89.ApComplete.hilbertInnerLimit

end ShiftLimits.Classical.Lp
