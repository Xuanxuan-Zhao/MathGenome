import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GContext

open CategoryTheory CategoryTheory.Functor
universe u
namespace PC2D1.FND04.GSums
open GContext
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {G H : Context.{u}} (A : Family G) (B : Family (extend A))

abbrev vert (x : G) : Family (A.obj x) := Grothendieck.ι (cats A) x ⋙ B
abbrev move {x y : G} (f : x ⟶ y) := ((cats A).map f).toFunctor
abbrev horizontal {x y : G} (f : x ⟶ y) :
    cats (vert A B x) ⟶ move A f ⋙ cats (vert A B y) :=
  whiskerRight (Grothendieck.ιNatTrans (F := cats A) f) (cats B)

abbrev action {x y : G} (f : x ⟶ y) :
    Ext (vert A B x) ⥤ Ext (vert A B y) :=
  Grothendieck.map (horizontal A B f) ⋙ Grothendieck.pre (cats (vert A B y)) (move A f)

structure Laws : Prop where
  unit : ∀ x : G, action A B (𝟙 x) = 𝟭 _
  mul : ∀ {x y z : G} (f : x ⟶ y) (g : y ⟶ z),
    action A B (f ≫ g) = action A B f ⋙ action A B g

def sum (l : Laws A B) : Family G where
  obj x := extend (vert A B x)
  map f := action A B f
  map_id := l.unit
  map_comp := l.mul

abbrev graph (a : Section A) : G ⥤ Ext A := pair A (H := G) ⟨𝟭 G, a⟩
abbrev Pairs := Σ a : Section A, Section (reindex B (H := G) (graph A a))
abbrev pull (r : H ⥤ G) : Family (extend (reindex A r)) := lift A r ⋙ B

def Packed (l : Laws A B) (p : Pairs A B) (s : Section (sum A B l)) : Prop :=
  (∀ x, s.obj x = (⟨p.1.obj x, p.2.obj x⟩ : Ext (vert A B x))) ∧
  ∀ {x y : G} (f : x ⟶ y),
    Grothendieck.Hom.base (s.map f) ≍ p.1.map f ∧
    Grothendieck.Hom.fiber (s.map f) ≍ p.2.map f

namespace Expected
def construction : Prop :=
  ∃ L : ∀ {G : Context.{u}} (A : Family G) (B : Family (extend A)), Laws A B,
  ∃ E : ∀ {G : Context.{u}} (A : Family G) (B : Family (extend A)),
    Pairs A B ≃ Section (sum A B (L A B)),
  ∀ {G : Context.{u}} (A : Family G) (B : Family (extend A)),
    (∀ p, Packed A B (L A B) p (E A B p) ∧ (E A B).symm (E A B p) = p) ∧
    (∀ s, E A B ((E A B).symm s) = s) ∧
    ∀ {H : Context.{u}} (r : H ⥤ G),
      sum (reindex A r) (pull A B r) (L _ _) = reindex (sum A B (L A B)) r ∧
      ∀ p : Pairs A B, E (reindex A r) (pull A B r)
        ⟨restrict p.1 r, restrict p.2 r⟩ ≍ restrict (E A B p) r
end Expected
end
end PC2D1.FND04.GSums
