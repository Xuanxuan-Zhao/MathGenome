import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Presentation

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.Presentation.Impl
open EffectiveSyntax
noncomputable section
universe u v w

abbrev Model : Language.{u,v} → Type (max u v) := @Presentation.Model
abbrev domain : ∀ {L : Language.{u,v}}, Model L → Type := @Presentation.Model.domain
abbrev diagram : ∀ {L : Language.{u,v}}, ∀ {D : Type}, Signature L → (D ↪ ℕ) → L.Structure D → Bool → Set ℕ := @Presentation.diagram
abbrev atomic : ∀ {L : Language.{u,v}}, Signature L → Model L → Set ℕ := @Presentation.atomic
abbrev elementary : ∀ {L : Language.{u,v}}, Signature L → Model L → Set ℕ := @Presentation.elementary
abbrev answer : ∀ {L : Language.{u,v}}, Signature L → Model L → ℕ → Bool := @Presentation.answer
abbrev isComputable : ∀ {L : Language.{u,v}}, Signature L → Model L → Prop := @Presentation.isComputable
abbrev fullAtomic : ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Set ℕ := @Presentation.fullAtomic
abbrev fullElementary : ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Set ℕ := @Presentation.fullElementary
abbrev fullComputable : ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Prop := @Presentation.fullComputable
abbrev computablyCategorical : ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Prop := @Presentation.computablyCategorical
abbrev relativelyCategorical : ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Prop := @Presentation.relativelyCategorical
abbrev uniformlyCategorical : ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Prop := @Presentation.uniformlyCategorical
abbrev Iso : ∀ {L : Language.{u,v}}, L.Structure ℕ → L.Structure ℕ → Type := @Presentation.Iso
abbrev copy : ∀ {L : Language.{u,v}}, L.Structure ℕ → L.Structure ℕ → Prop := @Presentation.copy
abbrev pullback : ∀ {L : Language.{u,v}}, ∀ {M : Type w}, L.Structure M → (ℕ ≃ M) → L.Structure ℕ := @Presentation.pullback
abbrev cylinder : ∀ {M : Type w} {k : ℕ}, (Fin k ↪ M) → Set (ℕ ≃ M) := @Presentation.cylinder
abbrev degree : Set ℕ → Set (Set ℕ) := @Presentation.degree
abbrev spectrum : ∀ {L : Language.{u,v}}, ∀ {M : Type w}, Signature L → L.Structure M → Set (Set (Set ℕ)) := @Presentation.spectrum

end
end PC2D1.FND05.Presentation.Impl
