import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C05_02

namespace PC2D1.FND04.ChosenCCC.Data
open CategoryTheory PC2D1.FND04.Evidence
universe u v w

/-- FND04-C05-03. Soundness in every chosen cartesian closed interpretation. -/
def Soundness : Prop := ∀ {Atom : Type u} {C : Type w} [Category.{v} C]
    (S : Data C) (ρ : Atom → C) {Γ : Ctx Atom} {A : Ty Atom}
    {s t : Tm Γ A}, Evidence.Equiv s t → S.term ρ s = S.term ρ t

end PC2D1.FND04.ChosenCCC.Data
