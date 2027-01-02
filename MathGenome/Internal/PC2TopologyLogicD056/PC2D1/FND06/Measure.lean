import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Measure

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.Measure

variable {V : Type u} [Nonempty V] (E : V → V → Prop)

abbrev measurable (k : V) : Prop := Core.measurableCardinal E k

theorem existsNormalMeasure (Z : SetTheory.models E Core.ZFC) (k : V)
    (h : measurable E k) : ∃ U, Core.normalMeasure E k U :=
  (measurabilityEquivalences E Z k h.1).2.2.1.mp h

theorem stronglyInaccessible (Z : SetTheory.models E Core.ZFC) (k : V)
    (h : measurable E k) :
    Core.satisfies E (Core.stronglyInaccessible ()) (fun _ => k) :=
  (measurabilityEquivalences E Z k h.1).1 h

theorem normalMeasureOfEmbedding (Z : SetTheory.models E Core.ZFC) (k : V)
    (hk : Core.uncountableInitialOrdinal E k) (M : Set V) (j : V → M)
    (emb : Core.classEmbedding E M j) (crit : Core.criticalPoint E M j k) :
    ∃ U, Core.normalMeasure E k U ∧ ∀ A, E A U ↔ Core.boolSubset E A k ∧ E k (j A).val :=
  (measurabilityEquivalences E Z k hk).2.2.2 M j emb crit

end PC2D1.FND06.Measure
