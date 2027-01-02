import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_03

namespace PC2D1.FND04.Modal

universe u

def selectedFrames (S : Set Scheme) (F : Frame) : Prop :=
  ∀ s ∈ S, s.condition F

def preorderFrame (F : Frame) : Prop :=
  (∀ x, F.R x x) ∧ (∀ x y z, F.R x y → F.R y z → F.R x z)

def equivalenceFrame (F : Frame) : Prop :=
  preorderFrame F ∧ (∀ x y, F.R x y → F.R y x)

def jointlySatisfiable (C : Frame.{u} → Prop) (Γ : Set Formula) : Prop :=
  ∃ M : Model.{u}, C M.toFrame ∧ ∃ w : M.W, ∀ A ∈ Γ, M.Sat w A

def compactOn (C : Frame → Prop) : Prop :=
  ∀ Γ : Set Formula, jointlySatisfiable C Γ ↔
    ∀ s : Finset Formula, (↑s : Set Formula) ⊆ Γ → jointlySatisfiable C ↑s

def stronglyCompleteOn (E : Set Formula) (C : Frame → Prop) : Prop :=
  ∀ (Γ : Set Formula) (A : Formula), LocalProof E Γ A ↔ LocalConsequence C Γ A

namespace Expected

def strongCompleteness : Prop :=
  ∀ S : Set Scheme, stronglyCompleteOn (schemeInstances S) (selectedFrames.{u} S)

def modalCompactness : Prop :=
  ∀ S : Set Scheme, compactOn (selectedFrames.{u} S)

def s4CompletenessCompactness : Prop :=
  stronglyCompleteOn S4 preorderFrame.{u} ∧ compactOn preorderFrame.{u}

def s5CompletenessCompactness : Prop :=
  stronglyCompleteOn S5 equivalenceFrame.{u} ∧ compactOn equivalenceFrame.{u}

end Expected
end PC2D1.FND04.Modal
