import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! Joint laws of the mesh positions in D03.02. -/

open MeasureTheory

universe u

namespace Geo05.Specs.MMeshCouple

/-- The law has each prescribed time marginal and is optimal on every adjacent pair. -/
def optimalMeshLawExists : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (n : ℕ) (μ : Fin (n + 1) → ProbabilityMeasure X),
    ∃ P : ProbabilityMeasure (Fin (n + 1) → X),
      (∀ i, P.map (fun x ↦ x i) = μ i) ∧
      (∀ i : Fin n, MCouplings.isOptimalCouplingValue (μ i.castSucc) (μ i.succ)
        (P.map (fun x ↦ (x i.castSucc, x i.succ))))

end Geo05.Specs.MMeshCouple
