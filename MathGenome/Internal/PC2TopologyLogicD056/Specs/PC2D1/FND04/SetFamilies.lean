import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetTheory
import Mathlib.SetTheory.ZFC.Basic

open JointFoundations.FND02.Core
universe u
namespace PC2D1.FND04.SetFamilies
noncomputable section

def emptyContext : ZFSet.{u} := {∅}

abbrev Family (G : ZFSet.{u}) := G → ZFSet.{u}
abbrev Term {G : ZFSet.{u}} (A : Family G) := (g : G) → ↥(A g)

variable {G H : ZFSet.{u}}

def graph (G : ZFSet.{u}) (f : Family G) : ZFSet.{u} :=
  ZFSet.range fun g : G => ZFSet.pair g.val (f g)

def termGraph {A : Family G} (t : Term A) : ZFSet.{u} :=
  graph G fun g => (t g).val

def mapGraph (r : H → G) : ZFSet.{u} := graph H fun h => (r h).val

def reindex (A : Family G) (r : H → G) : Family H := A ∘ r

def reindexTerm {A : Family G} (t : Term A) (r : H → G) : Term (reindex A r) :=
  fun h => t (r h)

def extend (A : Family G) : ZFSet.{u} :=
  ZFSet.iUnion fun g : G => ZFSet.range fun a : A g => ZFSet.pair g.val a.val

def tag (A : Family G) (g : G) (a : A g) : extend A :=
  ⟨ZFSet.pair g.val a.val, ZFSet.mem_iUnion.mpr ⟨g, ZFSet.mem_range.mpr ⟨a, rfl⟩⟩⟩

theorem exists_tag (A : Family G) (z : extend A) :
    ∃ p : Σ g : G, ↥(A g), tag A p.1 p.2 = z := by
    obtain ⟨g, hg⟩ := ZFSet.mem_iUnion.mp z.property
    obtain ⟨a, ha⟩ := ZFSet.mem_range.mp hg
    exact ⟨⟨g, a⟩, Subtype.ext ha⟩

def components (A : Family G) (z : extend A) : Σ g : G, ↥(A g) :=
  Classical.choose (exists_tag A z)

def lift (A : Family G) (r : H → G) (z : extend (reindex A r)) : extend A :=
  let p := components (reindex A r) z
  tag A (r p.1) p.2

/- Relational forms for internal sets. Every graph, including a family,
is itself an element of the carrier. Arguments end with the output set. -/
variable {M : Type u} (E : M → M → Prop)

def IsEmptyContext (G : M) : Prop :=
  ∃ e, (∀ x, ¬ E x e) ∧ ∀ x, E x G ↔ x = e

def IsFamily (G A : M) : Prop := graphOn E A G

def IsMap (H G r : M) : Prop :=
  graphOn E r H ∧ ∀ h g, graphValue E r h g → E g G

def IsTerm (G A t : M) : Prop :=
  IsFamily E G A ∧ graphOn E t G ∧
  ∀ g X a, graphValue E A g X → graphValue E t g a → E a X

def IsExtension (G A D : M) : Prop :=
  IsFamily E G A ∧ ∀ z, E z D ↔
    ∃ g X a, E g G ∧ graphValue E A g X ∧ E a X ∧ kuratowski E g a z

/-- Applies equally to a family graph and a section graph. -/
def IsReindex (H G r f b : M) : Prop :=
  IsMap E H G r ∧ graphOn E f G ∧ graphOn E b H ∧
    ∀ h g, graphValue E r h g → ∀ x, graphValue E b h x ↔ graphValue E f g x

def IsLift (H G r A B D D' l : M) : Prop :=
  IsReindex E H G r A B ∧ IsExtension E G A D ∧ IsExtension E H B D' ∧
  IsMap E D' D l ∧ ∀ z w, graphValue E l z w ↔
    E z D' ∧ ∃ h g a, kuratowski E h a z ∧ graphValue E r h g ∧ kuratowski E g a w

end
end PC2D1.FND04.SetFamilies

namespace PC2D1.FND04.SetFamilies.Expected
def emptyContextType := ZFSet.{u}
def FamilyType := ZFSet.{u} → Type (u+1)
def TermType := ∀ {G : ZFSet.{u}}, Family G → Type (u+1)
def graphType := ∀ G : ZFSet.{u}, Family G → ZFSet.{u}
def termGraphType := ∀ {G : ZFSet.{u}} {A : Family G}, Term A → ZFSet.{u}
def mapGraphType := ∀ {G H : ZFSet.{u}}, (H → G) → ZFSet.{u}
def reindexType := ∀ {G H : ZFSet.{u}}, Family G → (H → G) → Family H
def reindexTermType := ∀ {G H : ZFSet.{u}} {A : Family G}, Term A → ∀ r : H → G, Term (reindex A r)
def extendType := ∀ {G : ZFSet.{u}}, Family G → ZFSet.{u}
def tagType := ∀ {G : ZFSet.{u}} (A : Family G) (g : G), ↥(A g) → ↥(extend A)
def componentsType := ∀ {G : ZFSet.{u}} (A : Family G), ↥(extend A) → Σ g : G, ↥(A g)
def liftType := ∀ {G H : ZFSet.{u}} (A : Family G) (r : H → G), ↥(extend (reindex A r)) → ↥(extend A)
def IsEmptyContextType := ∀ {M : Type u}, (M → M → Prop) → M → Prop
def IsFamilyType := ∀ {M : Type u}, (M → M → Prop) → M → M → Prop
def IsMapType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → Prop
def IsTermType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → Prop
def IsExtensionType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → Prop
def IsReindexType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → M → M → Prop
def IsLiftType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → M → M → M → M → M → Prop
def liftTag : Prop := ∀ {G H : ZFSet.{u}} (A : Family G) (r : H → G)
    (h : H) (a : A (r h)), lift A r (tag (reindex A r) h a) = tag A (r h) a
end PC2D1.FND04.SetFamilies.Expected
