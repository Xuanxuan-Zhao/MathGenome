import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_05

namespace PC2D1.FND06.C01_05
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

theorem image_isomorphism {f : X → Y} {s : Set X}
    (hf : Measurable f) (hs : MeasurableSet s) (hi : Set.InjOn f s) :
    MeasurableSet (f '' s) ∧ ∃ e : s ≃ᵐ (f '' s), ∀ x : s, (e x).val = f x.val := by
  letI := upgradeStandardBorel Y
  refine ⟨hs.image_of_measurable_injOn hf hi, ?_⟩
  let e := Equiv.Set.imageOfInjOn f s hi
  have he : Measurable e := (hf.comp measurable_subtype_coe).subtype_mk
  letI := hs.standardBorel
  have hinv : Measurable e.symm := by
    apply (he.measurableEmbedding e.injective).measurable_comp_iff.mp
    rw [e.self_comp_symm]
    exact measurable_id
  exact ⟨⟨e, he, hinv⟩, fun _ => rfl⟩

theorem borel_cantor_bernstein {f : X → Y} {g : Y → X}
    (hf : Measurable f) (hi : Function.Injective f)
    (hg : Measurable g) (hj : Function.Injective g) : Nonempty (X ≃ᵐ Y) :=
  ⟨PolishSpace.borelSchroederBernstein hf hi hg hj⟩

end PC2D1.FND06.C01_05
