import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal

namespace PC2D1.FND04.Modal

universe u v

def atomName : Type := Atom

def syntaxTree : Type := Formula

def kripkeFrame : Type (u+1) := Frame.{u}

def kripkeModel : Type (u+1) := Model.{u}

def diamond : Formula → Formula := Formula.dia

def subformulas : Formula → Finset Formula := Formula.subformulas

def modalDepth : Formula → ℕ := Formula.depth

def atoms : Formula → Finset Atom := Formula.atoms

def over : Set Atom → Formula → Prop := Formula.over

def satisfaction : (M : Model.{u}) → M.W → Formula → Prop := Model.Sat.{u}

def reachable : (M : Model.{u}) → M.W → Set M.W := Model.reachable.{u}

def generated : (M : Model.{u}) → M.W → Model.{u} := Model.generated.{u}

def agreement : Set Atom → (M : Model.{u}) → (N : Model.{v}) → M.W → N.W → Prop := Model.Agree.{u,v}

def bisimulation : Set Atom → (M : Model.{u}) → (N : Model.{v}) → (M.W → N.W → Prop) → Prop := Model.Bisimulation.{u,v}

def valid : Frame.{u} → Formula → Prop := Frame.Valid.{u}

def localConsequence : (Frame.{u} → Prop) → Set Formula → Formula → Prop := LocalConsequence.{u}

theorem Model.box_of_dead_end (M : Model) (w : M.W)
    (h : ∀ v, ¬ M.R w v) (A : Formula) : M.Sat w (.box A) := by
  rw [Model.Sat]
  exact fun v e => (h v e).elim

theorem Model.sat_dia (M : Model) (w : M.W) (A : Formula) :
    M.Sat w A.dia ↔ ∃ v, M.R w v ∧ M.Sat v A := by
  simp only [Formula.dia, Model.Sat, not_forall, exists_prop, not_not]

end PC2D1.FND04.Modal
