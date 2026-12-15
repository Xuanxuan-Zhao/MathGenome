import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCouplings
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Feasibility, compactness and attainment for the quadratic transport problem. -/

open MeasureTheory

universe u

namespace Geo05

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
/-- The independent product law is a feasible coupling. -/
theorem couplings_nonempty (μ ν : ProbabilityMeasure X) : (couplings μ ν).Nonempty :=
  ⟨μ.prod ν, ProbabilityMeasure.map_fst_prod μ ν, ProbabilityMeasure.map_snd_prod μ ν⟩

/-- Prescribing both marginals gives a closed subset of the compact space of laws. -/
theorem isCompact_couplings (μ ν : ProbabilityMeasure X) : IsCompact (couplings μ ν) := by
  have hfst : IsClosed {π : ProbabilityMeasure (X × X) | π.map Prod.fst = μ} :=
    isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  have hsnd : IsClosed {π : ProbabilityMeasure (X × X) | π.map Prod.snd = ν} :=
    isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const
  exact (hfst.inter hsnd).isCompact

/-- The squared distance is a bounded continuous test function on the compact square. -/
theorem continuous_transportCost :
    Continuous (transportCost : ProbabilityMeasure (X × X) → ℝ) := by
  let cost : C(X × X, ℝ) :=
    ⟨fun z => dist z.1 z.2 ^ (2 : ℕ), (continuous_fst.dist continuous_snd).pow 2⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap cost

/-- A quadratic transport minimizer exists for each pair of laws on the compact base. -/
theorem exists_optimalCoupling (μ ν : ProbabilityMeasure X) :
    ∃ π, IsOptimalCoupling μ ν π := by
  have hcompact : IsCompact (transportCost '' couplings μ ν) :=
    (isCompact_couplings μ ν).image continuous_transportCost
  obtain ⟨_, ⟨π, hπ, rfl⟩, hmin⟩ :=
    hcompact.exists_isLeast ((couplings_nonempty μ ν).image transportCost)
  have hleast : IsLeast (transportCost '' couplings μ ν) (transportCost π) :=
    ⟨⟨π, hπ, rfl⟩, hmin⟩
  exact ⟨π, hπ, hleast.csInf_eq.symm⟩

private theorem transportCost_nonneg (π : ProbabilityMeasure (X × X)) :
    0 ≤ transportCost π :=
  integral_nonneg fun z => sq_nonneg (dist z.1 z.2)

private theorem w2_sq_eq_optimalCost (μ ν : ProbabilityMeasure X) :
    W2 μ ν ^ (2 : ℕ) = optimalCost μ ν := by
  obtain ⟨π, _, hπ⟩ := exists_optimalCoupling μ ν
  exact Real.sq_sqrt (hπ ▸ transportCost_nonneg π)

/-- A feasible coupling is optimal exactly when its cost is the squared distance of its laws. -/
theorem isOptimalCoupling_iff_cost_eq_w2_sq (μ ν : ProbabilityMeasure X)
    (π : ProbabilityMeasure (X × X)) (hπ : π ∈ couplings μ ν) :
    IsOptimalCoupling μ ν π ↔ transportCost π = W2 μ ν ^ (2 : ℕ) := by
  rw [w2_sq_eq_optimalCost, IsOptimalCoupling, and_iff_right hπ]

/-- Every feasible cost bounds the squared Wasserstein distance from above. -/
theorem w2_sq_le_transportCost (μ ν : ProbabilityMeasure X)
    (π : ProbabilityMeasure (X × X)) (hπ : π ∈ couplings μ ν) :
    W2 μ ν ^ (2 : ℕ) ≤ transportCost π := by
  rw [w2_sq_eq_optimalCost, optimalCost]
  have hbdd : BddBelow (transportCost '' couplings μ ν) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, _, rfl⟩
    exact transportCost_nonneg ρ
  exact csInf_le hbdd ⟨π, hπ, rfl⟩

end Geo05
