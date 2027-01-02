import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal
import Mathlib.Data.Fintype.Card

namespace PC2D1.FND04.BoxSystem
open Modal Formula
universe u

def subst (σ : Atom → Formula) : Formula → Formula
  | atom p => σ p
  | bot => bot
  | top => top
  | neg A => neg (subst σ A)
  | conj A B => conj (subst σ A) (subst σ B)
  | disj A B => disj (subst σ A) (subst σ B)
  | imp A B => imp (subst σ A) (subst σ B)
  | iff A B => iff (subst σ A) (subst σ B)
  | box A => box (subst σ A)

def replaceAtom (p : Atom) (H : Formula) (q : Atom) : Formula :=
  if q = p then H else atom q

def fixedBox (p : Atom) (B : Formula) : Formula :=
  box (subst (replaceAtom p top) B)

/-- The list gives the elimination order. B i is the body under the ith box. -/
def solve : List Atom → (Atom → Formula) → Atom → Formula
  | [], _ => atom
  | p :: ps, B =>
    let σ := replaceAtom p (fixedBox p (B p))
    let τ := solve ps (fun i => subst σ (B i))
    fun i => subst τ (σ i)

def GLFrame (F : Frame.{u}) : Prop :=
  Finite F.W ∧ (∀ ⦃x y z⦄, F.R x y → F.R y z → F.R x z) ∧ ∀ x, ¬ F.R x x

namespace Expected

def solverType := List Atom → (Atom → Formula) → Atom → Formula
def solverValue : solverType := solve

def uniform : Prop :=
  ∀ (F : Frame.{u}) (A : Formula) (σ : Atom → Formula),
    F.Valid A → F.Valid (subst σ A)

def single : Prop :=
  ∀ (F : Frame.{u}), GLFrame F → ∀ (p : Atom) (B : Formula),
    F.Valid (iff (fixedBox p B) (box (subst (replaceAtom p (fixedBox p B)) B)))

def simultaneous : Prop :=
  ∀ (F : Frame.{u}), GLFrame F → ∀ (ps : List Atom), ps.Nodup →
    ∀ (B : Atom → Formula) (i : Atom), i ∈ ps →
      F.Valid (iff (solve ps B i) (box (subst (solve ps B) (B i))))

def support : Prop :=
  ∀ (ps : List Atom) (B : Atom → Formula) (i : Atom), i ∈ ps →
    ∀ a ∈ (solve ps B i).atoms, a ∉ ps ∧ ∃ j ∈ ps, a ∈ (B j).atoms

def parameters : Prop :=
  ∀ (ps : List Atom) (B : Atom → Formula) (i : Atom), i ∉ ps → solve ps B i = atom i

def empty : Prop := ∀ B : Atom → Formula, solve [] B = atom

end Expected
end PC2D1.FND04.BoxSystem
