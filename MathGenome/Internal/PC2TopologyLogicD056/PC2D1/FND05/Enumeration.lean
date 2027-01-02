import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.Enumeration
noncomputable section

namespace Impl
abbrev W : ℕ → Set ℕ := @Enumeration.W
abbrev WStage : ℕ → ℕ → Set ℕ := @Enumeration.WStage
abbrev Semidecides : (ℕ → Part ℕ) → Set ℕ → Prop := @Enumeration.Semidecides
abbrev CE : Set ℕ → Prop := @Enumeration.CE
abbrev DecidableSet : Set ℕ → Prop := @Enumeration.DecidableSet
abbrev relationCode : ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Set ℕ := @Enumeration.relationCode
abbrev CERelation : ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Prop := @Enumeration.CERelation
abbrev DecidableRelation : ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Prop := @Enumeration.DecidableRelation
abbrev OutputStream : (ℕ → ℕ) → Prop := @Enumeration.OutputStream
abbrev Silent : (ℕ → ℕ) → ℕ → Prop := @Enumeration.Silent
abbrev entries : (ℕ → ℕ) → Set ℕ := @Enumeration.entries
abbrev Enumerates : (ℕ → ℕ) → Set ℕ → Prop := @Enumeration.Enumerates
abbrev ManyOneMap : (ℕ → ℕ) → Set ℕ → Set ℕ → Prop := @Enumeration.ManyOneMap
abbrev OneOneMap : (ℕ → ℕ) → Set ℕ → Set ℕ → Prop := @Enumeration.OneOneMap
abbrev ManyOne : Set ℕ → Set ℕ → Prop := @Enumeration.ManyOne
abbrev OneOne : Set ℕ → Set ℕ → Prop := @Enumeration.OneOne
abbrev ManyOneComplete : Set ℕ → Prop := @Enumeration.ManyOneComplete
abbrev OneOneComplete : Set ℕ → Prop := @Enumeration.OneOneComplete
abbrev K : Set ℕ := @Enumeration.K
abbrev K₀ : Set ℕ := @Enumeration.K₀
abbrev H : Set ℕ := @Enumeration.H
abbrev indexSet : Set (ℕ → Part ℕ) → Set ℕ := @Enumeration.indexSet
abbrev Extensional : Set ℕ → Prop := @Enumeration.Extensional
abbrev Separator : Set ℕ → Set ℕ → Set ℕ → Prop := @Enumeration.Separator
abbrev A₀ : Set ℕ := @Enumeration.A₀
abbrev A₁ : Set ℕ := @Enumeration.A₁
abbrev ProductiveWitness : (ℕ → Part ℕ) → Set ℕ → Prop := @Enumeration.ProductiveWitness
abbrev Productive : Set ℕ → Prop := @Enumeration.Productive
abbrev Creative : Set ℕ → Prop := @Enumeration.Creative
abbrev Simple : Set ℕ → Prop := @Enumeration.Simple
end Impl

theorem nullary (R : (Fin 0 → ℕ) → Prop) (u : ℕ) :
    u ∈ relationCode R ↔ u = 0 ∧ R Fin.elim0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have he : x = Fin.elim0 := funext fun i => Fin.elim0 i
    subst x
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, h⟩
    exact ⟨Fin.elim0, h, rfl⟩

theorem manyOneComp {f g A B C} (hf : ManyOneMap f A B) (hg : ManyOneMap g B C) :
    ManyOneMap (g ∘ f) A C :=
  ⟨hg.1.comp hf.1, fun x => (hf.2 x).trans (hg.2 (f x))⟩

theorem oneOneComp {f g A B C} (hf : OneOneMap f A B) (hg : OneOneMap g B C) :
    OneOneMap (g ∘ f) A C :=
  ⟨manyOneComp hf.1 hg.1, hg.2.comp hf.2⟩

theorem extensionalIndex (P : Set (ℕ → Part ℕ)) : Extensional (indexSet P) := by
  intro e d h
  change Register.phi e ∈ P ↔ Register.phi d ∈ P
  rw [h]

end
end PC2D1.FND05.Enumeration
