import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Operads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OrderedOperads

namespace JointFoundations.FND08
open ModuleColor
universe w

/-- No marked colors, so the profile imposes no restriction on orders. -/
def Ass : SymmetricColoredOperad.{0,w,w} :=
  Ordered.operad (fun _ : Unit => False) false

/-- Left modules have the marked input last. -/
def LM : SymmetricColoredOperad.{0,w,w} :=
  Ordered.operad (· = m) false

/-- Right modules have the marked input first. -/
def RM : SymmetricColoredOperad.{0,w,w} :=
  Ordered.operad (· = m) true

theorem moduleProfile {I : Type w} [Finite I] {x : I → ModuleColor} {first : Bool}
    (f : Ordered.Operation (· = m) first x m) :
    (∃! i, x i = m) ∧ ∀ i j, x i = a → x j = m →
      if first then f.lt j i else f.lt i j := by
  constructor
  · obtain ⟨i, hi⟩ := f.output.mp rfl
    refine ⟨i, hi, fun j hj => ?_⟩
    rcases f.tri j i with h | h | h
    · exact (f.extreme h (by cases first <;> assumption)).elim
    · exact h
    · exact (f.extreme h (by cases first <;> assumption)).elim
  · intro i j hi hj
    have ne : i ≠ j := by
      rintro rfl
      rw [hi] at hj
      contradiction
    cases first
    · exact (f.tri i j).resolve_right (fun h => h.elim ne (fun k => f.extreme k hj))
    · exact (f.tri j i).resolve_right (fun h => h.elim ne.symm (fun k => f.extreme k hj))

theorem algebraProfile {I : Type w} [Finite I] {x : I → ModuleColor} {first : Bool}
    (f : Ordered.Operation (· = m) first x a) (i : I) : x i = a := by
  cases h : x i with
  | a => rfl
  | m => cases f.output.mpr ⟨i, h⟩

theorem assNullary (I : Type w) [Finite I] [IsEmpty I] :
    Nonempty (Unique (Ass.Op (fun _ : I => ()) ())) := by
  let emptyOrder : Ordered.Operation (fun _ : Unit => False) false (fun _ : I => ()) () :=
    { lt := fun _ _ => False
      irrefl := fun _ => id
      trans := fun h => h.elim
      tri := fun i => isEmptyElim i
      output := ⟨False.elim, fun ⟨_, h⟩ => h⟩
      extreme := fun h => h.elim }
  exact ⟨{ default := emptyOrder
           uniq := fun f => Ordered.Operation.ext f emptyOrder (fun i => isEmptyElim i) }⟩

/-- Every order on an all-algebra profile is allowed, including the empty order. -/
def algebraOrder {I : Type w} {x : I → ModuleColor} (first : Bool)
    (ha : ∀ i, x i = a) (r : I → I → Prop) (irr : ∀ i, ¬ r i i)
    (tr : ∀ {i j k}, r i j → r j k → r i k)
    (tri : ∀ i j, r i j ∨ i = j ∨ r j i) :
    Ordered.Operation (· = m) first x a where
  lt := r
  irrefl := irr
  trans := tr
  tri := tri
  output := by simp [ha]
  extreme := by simp [ha]

/-- Admit any strict linear order having the specified unique module
input at the correct end. -/
def moduleOrder {I : Type w} {x : I → ModuleColor} (first : Bool)
    (hm : ∃! i, x i = m) (r : I → I → Prop) (irr : ∀ i, ¬ r i i)
    (tr : ∀ {i j k}, r i j → r j k → r i k)
    (tri : ∀ i j, r i j ∨ i = j ∨ r j i)
    (pos : ∀ i j, x i = a → x j = m → if first then r j i else r i j) :
    Ordered.Operation (· = m) first x m where
  lt := r
  irrefl := irr
  trans := tr
  tri := tri
  output := ⟨fun _ => hm.exists, fun _ => rfl⟩
  extreme := by
    intro i j h
    have ne : i ≠ j := fun e => irr j (e ▸ h)
    cases first
    · intro hi
      cases hj : x j with
      | a => exact irr i (tr h (pos j i hj hi))
      | m => exact ne (hm.unique hi hj)
    · intro hj
      cases hi : x i with
      | a => exact irr i (tr h (pos i j hi hj))
      | m => exact ne (hm.unique hi hj)

end JointFoundations.FND08
