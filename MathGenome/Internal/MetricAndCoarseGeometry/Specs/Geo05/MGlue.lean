import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! Gluing of probability laws for D03.02 and D03.07. -/

open MeasureTheory

universe u v w

namespace Geo05.Specs.MGlue

/-- Extend a law by a second coordinate with the prescribed joint law over a Borel map. -/
def exists_glued_law_type : Prop :=
  ∀ {A : Type u} {B : Type v} {C : Type w}
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
    [MetricSpace C] [MeasurableSpace C] [BorelSpace C] [CompactSpace C]
    (P : ProbabilityMeasure A) (e : A → B) (q : ProbabilityMeasure (B × C)),
    Measurable e → q.map Prod.fst = P.map e →
    ∃ r : ProbabilityMeasure (A × C),
      r.map Prod.fst = P ∧ r.map (fun z ↦ (e z.1, z.2)) = q

/-- Compatible adjacent laws on pairs are the adjacent marginals of a law on triples. -/
def exists_glued_triple_type : Prop :=
  ∀ {A : Type u} {B : Type v} {C : Type w}
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
    [MetricSpace C] [MeasurableSpace C] [BorelSpace C] [CompactSpace C]
    (p : ProbabilityMeasure (A × B)) (q : ProbabilityMeasure (B × C)),
    p.map Prod.snd = q.map Prod.fst →
    ∃ r : ProbabilityMeasure (A × B × C),
      r.map (fun z ↦ (z.1, z.2.1)) = p ∧ r.map Prod.snd = q

/-- The same gluing expressed using the shared coupling set on a compact metric space. -/
def exists_glued_couplings_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ₀ μ₁ μ₂ : ProbabilityMeasure X} {p q : ProbabilityMeasure (X × X)},
    p ∈ MCouplings.couplingsValue μ₀ μ₁ → q ∈ MCouplings.couplingsValue μ₁ μ₂ →
    ∃ r : ProbabilityMeasure (X × X × X),
      r.map (fun z ↦ (z.1, z.2.1)) = p ∧ r.map Prod.snd = q

end Geo05.Specs.MGlue
