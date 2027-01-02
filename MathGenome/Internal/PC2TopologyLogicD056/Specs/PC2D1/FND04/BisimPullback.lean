import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal

namespace PC2D1.FND04.BisimPullback

open PC2D1.FND04.Modal

universe u v


/-- Worlds are related pairs. Atoms outside both vocabularies are false. -/
def pairModel (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) : Model.{max u v} where
  W := {z : M.W × N.W // Z z.1 z.2}
  inhabitedWorlds := by
    obtain ⟨x, y, h⟩ := hne
    exact ⟨⟨(x,y),h⟩⟩
  R a b := M.R a.val.1 b.val.1 ∧ N.R a.val.2 b.val.2
  val p := {a | (p ∈ S ∧ a.val.1 ∈ M.val p) ∨ (p ∈ T ∧ a.val.2 ∈ N.val p)}

namespace Expected

def modelType := (S T : Set Atom) → (M : Model.{u}) → (N : Model.{v}) →
  (Z : M.W → N.W → Prop) → (∃ x y, Z x y) → Model.{max u v}

def modelValue : modelType.{u,v} := pairModel.{u,v}

def overlapType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    ∀ (a : P.W) (p : Atom), p ∈ S ∩ T →
      (a.val.1 ∈ M.val p ↔ a.val.2 ∈ N.val p)

def leftPreservesType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    ∀ a b : P.W, P.R a b → M.R a.val.1 b.val.1

def leftLiftsType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    ∀ (a : P.W) (x : M.W), M.R a.val.1 x →
      ∃ b : P.W, P.R a b ∧ b.val.1 = x

def leftValType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    ∀ p ∈ S, P.val p = (fun a : P.W => a.val.1) ⁻¹' M.val p

def leftGraphType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    Model.Bisimulation S P M (fun a x => a.val.1 = x)

def rightPreservesType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    ∀ a b : P.W, P.R a b → N.R a.val.2 b.val.2

def rightLiftsType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    ∀ (a : P.W) (x : N.W), N.R a.val.2 x →
      ∃ b : P.W, P.R a b ∧ b.val.2 = x

def rightValType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    ∀ p ∈ T, P.val p = (fun a : P.W => a.val.2) ⁻¹' N.val p

def rightGraphType : Prop :=
  ∀ (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y), Model.Bisimulation (S ∩ T) M N Z →
    let P := pairModel S T M N Z hne
    Model.Bisimulation T P N (fun a x => a.val.2 = x)

end Expected

end PC2D1.FND04.BisimPullback
