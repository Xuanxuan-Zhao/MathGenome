import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_04

open CategoryTheory CategoryTheory.Limits Opposite
open Specs.JointFoundations.FND08.Ends
namespace JointFoundations.FND08.Ends

theorem endFormula : Specs.JointFoundations.FND08.Ends.endFormula := by
  intro A _ C _ H _ _ _
  constructor
  · intro a b f
    have h := congrArg (fun k => k ≫ Pi.π (targets H) ⟨a,b,f⟩)
      (equalizer.condition (left H) (right H))
    simpa only [left, right, Category.assoc, Pi.lift_comp_π] using h
  · intro X q hq
    have h : Pi.lift q ≫ left H = Pi.lift q ≫ right H := by
      apply Pi.hom_ext
      rintro ⟨a,b,f⟩
      simpa only [left, right, Category.assoc, Pi.lift_comp_π,
        Pi.lift_comp_π_assoc] using hq a b f
    refine ⟨equalizer.lift _ h, ?_, ?_⟩
    · intro a
      rw [← Category.assoc, equalizer.lift_ι, Pi.lift_comp_π]
    · intro k hk
      apply equalizer.hom_ext
      rw [equalizer.lift_ι]
      apply Pi.hom_ext
      intro a
      rw [Category.assoc, Pi.lift_comp_π]
      exact hk a

theorem coendFormula : Specs.JointFoundations.FND08.Ends.coendFormula := by
  intro A _ C _ H _ _ _
  constructor
  · intro a b f
    have h := congrArg (fun k => Sigma.ι (sources H) ⟨a,b,f⟩ ≫ k)
      (coequalizer.condition (coLeft H) (coRight H))
    simpa only [coLeft, coRight, Category.assoc, Sigma.ι_comp_desc_assoc] using h
  · intro X q hq
    have h : coLeft H ≫ Sigma.desc q = coRight H ≫ Sigma.desc q := by
      apply Sigma.hom_ext
      rintro ⟨a,b,f⟩
      simpa only [coLeft, coRight, Category.assoc, Sigma.ι_comp_desc,
        Sigma.ι_comp_desc_assoc] using hq a b f
    refine ⟨coequalizer.desc _ h, ?_, ?_⟩
    · intro a
      rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]
    · intro k hk
      apply coequalizer.hom_ext
      rw [coequalizer.π_desc]
      apply Sigma.hom_ext
      intro a
      rw [← Category.assoc, Sigma.ι_comp_desc]
      exact hk a

theorem homEnd : Specs.JointFoundations.FND08.Ends.homEnd := by
  intro A _ C _ _ _ F G
  constructor
  · apply small_of_injective (f := fun η : F ⟶ G => η.app)
    intro α β h
    exact NatTrans.ext h
  intro X p
  constructor
  · intro h
    refine ⟨fun x => { app := fun a => p a x, naturality := ?_ }, fun _ _ => rfl, ?_⟩
    · intro a b f
      have e := h a b f x
      change F.map (𝟙 a) ≫ p a x ≫ G.map f = F.map f ≫ p b x ≫ G.map (𝟙 b) at e
      simpa using e.symm
    · intro k hk
      funext x
      exact NatTrans.ext (funext fun a => hk a x)
  · rintro ⟨k, hk, _⟩ a b f x
    change F.map (𝟙 a) ≫ p a x ≫ G.map f = F.map f ≫ p b x ≫ G.map (𝟙 b)
    rw [← hk, ← hk]
    simp

end JointFoundations.FND08.Ends
