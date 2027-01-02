import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCalc

namespace PC2D1.FND04.OmegaCalc
namespace Interface
def OpenTerm := @PC2D1.FND04.OmegaCalc.OpenTerm
def Term := @PC2D1.FND04.OmegaCalc.Term
def next := @PC2D1.FND04.OmegaCalc.next
def binary := @PC2D1.FND04.OmegaCalc.binary
def subOpen := @PC2D1.FND04.OmegaCalc.subOpen
def subTerm := @PC2D1.FND04.OmegaCalc.subTerm
def shift := @PC2D1.FND04.OmegaCalc.shift
def liftSub := @PC2D1.FND04.OmegaCalc.liftSub
def Form := @PC2D1.FND04.OmegaCalc.Form
def dual := @PC2D1.FND04.OmegaCalc.dual
def rank := @PC2D1.FND04.OmegaCalc.rank
def subForm := @PC2D1.FND04.OmegaCalc.subForm
def Closed := @PC2D1.FND04.OmegaCalc.Closed
def inst := @PC2D1.FND04.OmegaCalc.inst
def evalOp := @PC2D1.FND04.OmegaCalc.evalOp
def normTerm := @PC2D1.FND04.OmegaCalc.normTerm
def bindName := @PC2D1.FND04.OmegaCalc.bindName
def argIndex := @PC2D1.FND04.OmegaCalc.argIndex
def nnf := @PC2D1.FND04.OmegaCalc.nnf
def normalize := @PC2D1.FND04.OmegaCalc.normalize
def Sequent := @PC2D1.FND04.OmegaCalc.Sequent
def atomX := @PC2D1.FND04.OmegaCalc.atomX
def Initial := @PC2D1.FND04.OmegaCalc.Initial
def Components := @PC2D1.FND04.OmegaCalc.Components
def Progression := @PC2D1.FND04.OmegaCalc.Progression
def Preds := @PC2D1.FND04.OmegaCalc.Preds
def Deriv := @PC2D1.FND04.OmegaCalc.Deriv
end Interface

universe u

theorem noOpenTerm (t : OpenTerm 0) : False := by
  induction t with
  | var i => exact Fin.elim0 i
  | _ => assumption

theorem closedTerm (t : Term 0) : ∃ n, t = .inl n := by
  cases t with
  | inl n => exact ⟨n, rfl⟩
  | inr a => exact (noOpenTerm a).elim

theorem progression_zero {p : Progression} {n : Nat} (hn : n ∈ p.domain)
    (minimal : ∀ m ∈ p.domain, ¬ p.before m n) {Γ : Sequent}
    (h : atomX true n ∈ Γ) (r : Nat) : Deriv.{u} (some p) r 0 Γ := by
  have empty (i : Preds p n) : False := minimal i.val i.property.1 i.property.2
  exact .prog rfl hn h (fun _ => 0) (fun i => (empty i).elim) (fun i => (empty i).elim)

end PC2D1.FND04.OmegaCalc
