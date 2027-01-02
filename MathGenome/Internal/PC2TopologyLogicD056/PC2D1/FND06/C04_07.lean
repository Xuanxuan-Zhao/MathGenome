import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FreeShift

namespace PC2D1.FND06.C04_07
open ShiftCode FreeShift
universe u

private theorem equivFull : Equivalence fullOrbit := by
  refine ⟨fun x => ⟨1, shone x⟩, ?_, ?_⟩
  · rintro x y ⟨g, h⟩
    exact ⟨g⁻¹, shinv h⟩
  · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨h*g, shmul _ _ _⟩

private theorem measurableFull :
    MeasurableSet {p : (F₂ → Bool) × (F₂ → Bool) | fullOrbit p.1 p.2} := by
  unfold fullOrbit
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun g =>
    measurableSet_eq_fun ((msh g).comp measurable_fst) measurable_snd

theorem universal : Expected.universal.{u} := by
  refine ⟨inferInstance, measurableFull, fun x => Set.countable_range (fun g : F₂ => shift g x),
    equivFull, ?_⟩
  intro X m std E hb hc
  obtain ⟨ρ, name, v, _, _, _, _, _, mv, _, _, red⟩ :=
    ShiftCode.coding E.r E.iseqv hb hc
  obtain ⟨c, mc, _, _, _, _, _, _, tr, _⟩ := ShiftCode.transfer
  exact ⟨c ∘ v, mc.comp mv, fun x y => (red x y).trans (tr (v x) (v y)).symm⟩

theorem freeUniversal : Expected.freeUniversal.{u} := by
  obtain ⟨hm, G, tree, _⟩ := FreeShift.generators
  refine ⟨hm, hm.standardBorel, ?_, ?_, ⟨G, tree⟩, ?_, ?_⟩
  · exact measurableFull.preimage
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd))
  · intro x
    apply (Set.countable_range (fun g : F₂ => move g x)).mono
    rintro y ⟨g, hg⟩
    exact ⟨g, Subtype.ext hg⟩
  · exact ⟨fun x => equivFull.refl x.val,
      fun {_ _} h => equivFull.symm h, fun {_ _ _} h k => equivFull.trans h k⟩
  · intro X m std E hb hc T ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f, mf, red, _⟩ :=
      FreeShift.products E.r E.iseqv hb hc T ht
    exact ⟨f, mf, red⟩

end PC2D1.FND06.C04_07
