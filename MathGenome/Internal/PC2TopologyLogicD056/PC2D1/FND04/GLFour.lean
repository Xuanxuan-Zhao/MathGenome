import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GLFour
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_01
import Mathlib.Order.WellFoundedSet

namespace PC2D1.FND04.Modal

universe u
open Formula

theorem lobValid (F : Frame.{u}) (hf : Finite F.W)
    (ht : ∀ x y z, F.R x y → F.R y z → F.R x z)
    (hi : ∀ x, ¬ F.R x x) (A : Formula) : F.Valid (lob A) := by
  let r : F.W → F.W → Prop := fun x y => F.R y x
  letI : IsStrictOrder F.W r := {
    irrefl := hi
    trans := fun x y z h k => ht z y x k h }
  have wf : WellFounded r :=
    Set.wellFoundedOn_univ.mp (Set.finite_univ.wellFoundedOn)
  intro V w
  simp only [lob, Model.Sat]
  intro h v hv
  let bad : Set F.W := {x | F.R w x ∧ ¬ (Model.mk F V).Sat x A}
  by_contra hn
  obtain ⟨m, hm, hmax⟩ := wf.has_min bad ⟨v, hv, hn⟩
  apply hm.2
  apply h m hm.1
  intro x hx
  by_contra hnx
  exact hmax x ⟨ht w m x hm.1 hx, hnx⟩ hx

theorem glSound {A : Formula} (d : TheoremProof GL A) (F : Frame.{u})
    (hf : Finite F.W) (ht : ∀ x y z, F.R x y → F.R y z → F.R x z)
    (hi : ∀ x, ¬ F.R x x) : F.Valid A := by
  apply d.valid F
  rintro _ ⟨B, rfl⟩
  exact lobValid F hf ht hi B

private theorem boxImp {A B : Formula} (h : TheoremProof GL (imp A B)) :
    TheoremProof GL (imp (box A) (box B)) :=
  .mp (.distribution A B) (.nec h)

private theorem chainImp {A B C : Formula} (h : TheoremProof GL (imp A B))
    (k : TheoremProof GL (imp B C)) : TheoremProof GL (imp A C) := by
  have t : TheoremProof GL (imp (imp A B) (imp (imp B C) (imp A C))) :=
    .boolean (imp (imp (atom 0) (atom 1)) (imp (imp (atom 1) (atom 2))
      (imp (atom 0) (atom 2)))) ⟨rfl, fun _ f g a => g (f a)⟩
      (fun | 0 => A | 1 => B | _ => C)
  exact .mp (.mp t h) k

theorem glFour (A : Formula) : TheoremProof GL (imp (box A) (box (box A))) := by
  let D := conj A (box A)
  have left : TheoremProof GL (imp D A) :=
    .boolean (imp (conj (atom 0) (atom 1)) (atom 0))
      ⟨rfl, fun _ h => h.1⟩ (fun | 0 => A | _ => box A)
  have right : TheoremProof GL (imp D (box A)) :=
    .boolean (imp (conj (atom 0) (atom 1)) (atom 1))
      ⟨rfl, fun _ h => h.2⟩ (fun | 0 => A | _ => box A)
  have pair : TheoremProof GL (imp (imp (box D) (box A)) (imp A (imp (box D) D))) :=
    .boolean (imp (imp (atom 2) (atom 1))
      (imp (atom 0) (imp (atom 2) (conj (atom 0) (atom 1)))))
      ⟨rfl, fun _ f a b => ⟨a, f b⟩⟩ (fun | 0 => A | 1 => box A | _ => box D)
  have step := boxImp (.mp pair (boxImp left))
  have ax : TheoremProof GL (lob D) := .extra ⟨D, rfl⟩
  exact chainImp (chainImp step ax) (boxImp right)

end PC2D1.FND04.Modal
