import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Kan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C03_02

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Category Opposite
open scoped CategoryTheory.Prod
open Specs.JointFoundations.FND08.Ends Specs.JointFoundations.FND08.KanFormula
namespace JointFoundations.FND08.KanFormula
set_option backward.isDefEq.respectTransparency false
universe i j k l m n

theorem cowedgeComma : Specs.JointFoundations.FND08.KanFormula.cowedgeComma := by
  intro A _ B _ C _ K F b _ X p
  constructor
  · intro h x y f
    have e := congrArg (Sigma.ι (copies K F b y.left x.left) y.hom ≫ ·)
      (h x.left y.left f.left)
    simp [copower] at e
    rw [CostructuredArrow.w f, K.map_id, id_comp] at e
    exact e.symm
  · intro h a d f
    apply Sigma.hom_ext
    intro u
    let g : CostructuredArrow.mk (K.map f ≫ u) ⟶ CostructuredArrow.mk u :=
      CostructuredArrow.homMk f
    simp [copower]
    rw [K.map_id, id_comp]
    simpa [copower, g] using (h _ _ g).symm

theorem wedgeComma : Specs.JointFoundations.FND08.KanFormula.wedgeComma := by
  intro A _ B _ C _ K F b _ X p
  constructor
  · intro h x y f
    have e := congrArg (· ≫ Pi.π (factors K F b x.right y.right) x.hom)
      (h x.right y.right f.right)
    simp [power] at e
    rw [StructuredArrow.w f, K.map_id, comp_id] at e
    rw [assoc]
    exact e
  · intro h a d f
    apply Pi.hom_ext
    intro u
    let g : StructuredArrow.mk u ⟶ StructuredArrow.mk (u ≫ K.map f) :=
      StructuredArrow.homMk f
    simp [power]
    rw [K.map_id, comp_id]
    simpa [power, g] using h _ _ g

theorem comparisons : Specs.JointFoundations.FND08.KanFormula.comparisons := by
  intro A _ B _ C _ K F L M
  constructor
  · intro η μ h k
    obtain ⟨f, hf⟩ := (h M).2 μ
    obtain ⟨g, hg⟩ := (k L).2 η
    dsimp at hf hg
    have fg : f ≫ g = 𝟙 L := by
      apply (h L).1
      dsimp only
      rw [whiskerLeft_comp, ← assoc, hf, hg, whiskerLeft_id', comp_id]
    have gf : g ≫ f = 𝟙 M := by
      apply (k M).1
      dsimp only
      rw [whiskerLeft_comp, ← assoc, hg, hf, whiskerLeft_id', comp_id]
    exact ⟨⟨f,g,fg,gf⟩, hf, fun e he => Iso.ext ((h M).1 (he.trans hf.symm))⟩
  · intro θ τ h k
    obtain ⟨f, hf⟩ := (k L).2 θ
    obtain ⟨g, hg⟩ := (h M).2 τ
    dsimp at hf hg
    have fg : f ≫ g = 𝟙 L := by
      apply (h L).1
      dsimp only
      rw [whiskerLeft_comp, assoc, hg, hf, whiskerLeft_id', id_comp]
    have gf : g ≫ f = 𝟙 M := by
      apply (k M).1
      dsimp only
      rw [whiskerLeft_comp, assoc, hf, hg, whiskerLeft_id', id_comp]
    exact ⟨⟨f,g,fg,gf⟩, hf, fun e he => Iso.ext ((k L).1 (he.trans hf.symm))⟩

theorem restrictionAdjoints : Specs.JointFoundations.FND08.KanFormula.restrictionAdjoints := by
  intro A _ B _ C _ K
  constructor
  · intro h
    choose L η e using h
    obtain ⟨T, a, _⟩ := leftFromUniversal ((whiskeringLeft A B C).obj K) L η
      (fun F G => (Function.bijective_iff_existsUnique _).mp (e F G))
    exact ⟨T, ⟨a⟩⟩
  · intro h
    choose R θ e using h
    obtain ⟨T, a, _⟩ := rightFromUniversal ((whiskeringLeft A B C).obj K) R θ
      (fun G F => (Function.bijective_iff_existsUnique _).mp (e F G))
    exact ⟨T, ⟨a⟩⟩

theorem pointwiseLeft : Specs.JointFoundations.FND08.KanFormula.pointwiseLeft := by
  intro A _ B _ C _ K F _
  obtain ⟨L, η, eq, bij, _⟩ := chosenLeftKan K F
    (fun b => colimit.cocone _) (fun b => colimit.isColimit _)
  have h : (LeftExtension.mk L η).IsPointwiseLeftKanExtension := fun b => by
    change IsColimit ((LeftExtension.mk L η).coconeAt b)
    rw [eq]
    exact colimit.isColimit _
  refine ⟨L, η, bij, fun b => ⟨h b⟩, ?_, by intro _ _; exact h.isIso_hom⟩
  intro b _
  let s := (LeftExtension.mk L η).coconeAt b
  have hs : IsColimit s := h b
  constructor
  · apply (cowedgeComma K F b _ _).mpr
    intro x y f
    simp only [injections, Sigma.ι_comp_desc]
    exact s.w f
  · intro X p hp
    let t : Cocone (CostructuredArrow.proj K b ⋙ F) :=
      Cocone.mk X
        { app := fun x => Sigma.ι (copies K F b x.left x.left) x.hom ≫ p x.left
          naturality := fun x y f => by
            simpa using (cowedgeComma K F b X p).mp hp x y f }
    refine ⟨hs.desc t, ?_, ?_⟩
    · intro a
      apply Sigma.hom_ext
      intro u
      rw [← assoc]
      simp only [injections, Sigma.ι_comp_desc]
      exact hs.fac t (CostructuredArrow.mk u)
    · intro k hk
      apply hs.hom_ext
      intro x
      rw [hs.fac]
      have e := congrArg (Sigma.ι (copies K F b x.left x.left) x.hom ≫ ·) (hk x.left)
      rw [← assoc] at e
      simp only [injections, Sigma.ι_comp_desc] at e
      exact e

theorem pointwiseRight : Specs.JointFoundations.FND08.KanFormula.pointwiseRight := by
  intro A _ B _ C _ K F _
  obtain ⟨R, θ, eq, bij, _⟩ := chosenRightKan K F
    (fun b => limit.cone _) (fun b => limit.isLimit _)
  have h : (RightExtension.mk R θ).IsPointwiseRightKanExtension := fun b => by
    change IsLimit ((RightExtension.mk R θ).coneAt b)
    rw [eq]
    exact limit.isLimit _
  refine ⟨R, θ, bij, fun b => ⟨h b⟩, ?_, by intro _ _; exact h.isIso_hom⟩
  intro b _
  let s := (RightExtension.mk R θ).coneAt b
  have hs : IsLimit s := h b
  constructor
  · apply (wedgeComma K F b _ _).mpr
    intro x y f
    simp only [projections, Pi.lift_comp_π]
    exact s.w f
  · intro X p hp
    let t : Cone (StructuredArrow.proj b K ⋙ F) :=
      Cone.mk X
        { app := fun x => p x.right ≫ Pi.π (factors K F b x.right x.right) x.hom
          naturality := fun x y f => by
            simpa using ((wedgeComma K F b X p).mp hp x y f).symm }
    refine ⟨hs.lift t, ?_, ?_⟩
    · intro a
      apply Pi.hom_ext
      intro u
      rw [assoc]
      simp only [projections, Pi.lift_comp_π]
      exact hs.fac t (StructuredArrow.mk u)
    · intro k hk
      apply hs.hom_ext
      intro x
      rw [hs.fac]
      have e := congrArg (· ≫ Pi.π (factors K F b x.right x.right) x.hom) (hk x.right)
      rw [assoc] at e
      simp only [projections, Pi.lift_comp_π] at e
      exact e

theorem transport : Specs.JointFoundations.FND08.KanFormula.transport := by
  intro A _ B _ C _ K F T b c v
  constructor
  · intro η _ _ a u
    simp only [injections, Sigma.ι_comp_desc, map_comp, assoc]
  · intro θ _ _ a u
    simp only [projections, Pi.lift_comp_π, map_comp, assoc]

theorem fullyFaithful : Specs.JointFoundations.FND08.KanFormula.fullyFaithful := by
  intro A _ B _ C _ K _ _ F T
  exact ⟨fun _ h => h.isIso_hom, fun _ h => h.isIso_hom⟩

end JointFoundations.FND08.KanFormula
