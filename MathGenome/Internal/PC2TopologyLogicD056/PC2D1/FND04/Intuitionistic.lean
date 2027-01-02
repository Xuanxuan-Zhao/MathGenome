import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Intuitionistic

namespace PC2D1.FND04.Intuitionistic
namespace Interface
def Formula := @PC2D1.FND04.Intuitionistic.Formula
def neg := @PC2D1.FND04.Intuitionistic.Formula.neg
def top := @PC2D1.FND04.Intuitionistic.Formula.top
def language := @PC2D1.FND04.Intuitionistic.language
def embed := @PC2D1.FND04.Intuitionistic.embed
def Context := @PC2D1.FND04.Intuitionistic.Context
def Tree := @PC2D1.FND04.Intuitionistic.Tree
def embedContext := @PC2D1.FND04.Intuitionistic.embedContext
def Checks := @PC2D1.FND04.Intuitionistic.Checks
def Derives := @PC2D1.FND04.Intuitionistic.Derives
def Upward := @PC2D1.FND04.Intuitionistic.Upward
def implication := @PC2D1.FND04.Intuitionistic.implication
def Valuation := @PC2D1.FND04.Intuitionistic.Valuation
def forcing := @PC2D1.FND04.Intuitionistic.forcing
def LocalConsequence := @PC2D1.FND04.Intuitionistic.LocalConsequence
end Interface

theorem checksEmbed {P : Type*} {Γ : Context P} {p : Tree P} {A : Formula P}
    (h : Checks Γ p A) : Deductions.Checks false (embedContext Γ) p (embed A) := by
  induction h with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | pair _ _ hp hq => exact .pair hp hq
  | fst _ hp => exact .fst hp
  | snd _ hp => exact .snd hp
  | inl _ hp => exact .inl hp
  | inr _ hp => exact .inr hp
  | split _ hi _ hj _ hd hp hq => exact .split hd hi hp hj hq
  | lam hi _ hp => exact .lam hi hp
  | app _ _ hp hq => exact .app hp hq
  | abort _ hp => exact .abort hp

end PC2D1.FND04.Intuitionistic
