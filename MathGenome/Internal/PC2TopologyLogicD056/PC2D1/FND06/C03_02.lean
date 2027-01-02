import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WitnessCantor
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_05

namespace PC2D1.FND06.C03_02
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic
universe u v

theorem closed_witness {X : Type u} {Z : Type v} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Z] [PolishSpace Z] (F : Set (X × Z)) (hc : IsClosed F)
    (hu : ¬ (Prod.fst '' F).Countable) :
    ∃ f : Cantor → F, Continuous f ∧ Function.Injective (fun x => (f x).val.1) :=
  WitnessCantor.exists_witness F hc hu

theorem analytic_contains_cantor {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {A : Set X} (ha : analytic A) (hu : ¬ A.Countable) :
    ∃ f : Cantor → X, Topology.IsEmbedding f ∧ Set.range f ⊆ A := by
  obtain ⟨F, hc, rfl⟩ := (C02_01.analytic_iff_closed A).mp ha
  obtain ⟨f, hf, hi⟩ := closed_witness F hc hu
  refine ⟨fun x => (f x).val.1, (hf.subtype_val.fst.isClosedEmbedding hi).isEmbedding, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨(f x).val, (f x).property, rfl⟩

theorem countable_singleton {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [Countable X] (x : X) : MeasurableSet ({x} : Set X) :=
  measurableSet_singleton x

theorem uncountable_equiv_cantor (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
    (hu : ¬ Countable X) : Nonempty (X ≃ᵐ Cantor) := by
  letI := upgradeStandardBorel X
  obtain ⟨f, hf, _⟩ := C01_02.cantor_embedding X
  obtain ⟨g, hg, _⟩ := analytic_contains_cantor (X := X)
    (C02_01.analytic_of_borel MeasurableSet.univ) (mt Set.countable_univ_iff.mp hu)
  exact C01_05.borel_cantor_bernstein hf.measurable hf.injective hg.continuous.measurable hg.injective

theorem isomorphic_iff_equinumerous {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y] :
    Nonempty (X ≃ᵐ Y) ↔ Nonempty (X ≃ Y) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv⟩
  rintro ⟨e⟩
  by_cases h : Countable X
  · letI : Countable Y := e.countable_iff.mp h
    exact ⟨⟨e, measurable_of_countable e, measurable_of_countable e.symm⟩⟩
  · obtain ⟨a⟩ := uncountable_equiv_cantor X h
    obtain ⟨b⟩ := uncountable_equiv_cantor Y (mt e.countable_iff.mpr h)
    exact ⟨a.trans b.symm⟩

end PC2D1.FND06.C03_02
