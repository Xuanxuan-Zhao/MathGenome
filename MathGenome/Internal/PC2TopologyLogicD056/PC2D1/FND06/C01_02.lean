import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_02

namespace PC2D1.FND06.C01_02
open PC2D1.FND05.SequenceTrees
universe u

theorem standardBorel_trace_iff {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (s : Set X) : StandardBorelSpace s ↔ MeasurableSet s := by
  refine ⟨fun hs => ?_, fun hs => hs.standardBorel⟩
  have he : MeasurableEmbedding (Subtype.val : s → X) :=
    measurable_subtype_coe.measurableEmbedding Subtype.val_injective
  simpa only [Subtype.range_val] using he.measurableSet_range

theorem cantor_embedding (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ f : X → Cantor, MeasurableEmbedding f ∧ MeasurableSet (Set.range f) ∧
      ∃ e : X ≃ᵐ Set.range f, ∀ x, (e x).val = f x := by
  obtain ⟨f, hf, hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have he := hf.measurableEmbedding hi
  refine ⟨f, he, he.measurableSet_range, he.equivRange, fun x => ?_⟩
  rw [he.equivRange_apply]

end PC2D1.FND06.C01_02
