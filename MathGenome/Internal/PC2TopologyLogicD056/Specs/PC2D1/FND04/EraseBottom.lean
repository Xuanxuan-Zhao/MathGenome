import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_01

namespace PC2D1.FND04.EraseBottom.Expected
open FirstOrder PC2D1.FND04.FOL Sequents
universe u v

def eraseK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Δ : Context L} (p : LKFree Γ (insert Formula.bot Δ)),
    ∃ q : LKFree Γ Δ, q.height = p.height

def replaceJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ : Context L} (p : LJFree Γ Formula.bot) (C : Pure L),
    ∃ q : LJFree Γ C, q.height = p.height

end PC2D1.FND04.EraseBottom.Expected
