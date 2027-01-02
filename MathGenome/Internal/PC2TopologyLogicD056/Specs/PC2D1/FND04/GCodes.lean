import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GSums
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GProducts
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GIdentity
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SmallFamily

open CategoryTheory
universe u
namespace PC2D1.FND04.GCodes
open GContext
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {κ : Cardinal.{u}} {G H : Context.{u+1}}

structure Code (κ : Cardinal.{u}) where
  set : ZFSet.{u}
  small : set ∈ ZFSet.vonNeumann κ.ord

instance : Groupoid.{u+1} (Code κ) where
  Hom X Y := ↥X.set ≃ ↥Y.set
  id X := Equiv.refl _
  comp e f := Equiv.trans e f
  inv e := Equiv.symm e
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl
  inv_comp e := Equiv.ext e.apply_symm_apply
  comp_inv e := Equiv.ext e.symm_apply_apply

abbrev U (κ : Cardinal.{u}) : Context.{u+1} := Grpd.of (Code κ)
abbrev universeFamily (κ : Cardinal.{u}) (G : Context.{u+1}) : Family G :=
  (Functor.const G).obj (U κ)
abbrev Codes (κ : Cardinal.{u}) (G : Context.{u+1}) := G ⥤ Code κ

def decode (κ : Cardinal.{u}) : U κ ⥤ Grpd.{u+1,u+1} where
  obj X := Grpd.of (Discrete ↥X.set)
  map {X Y} e := Discrete.functor fun a : X.set =>
    Discrete.mk ((show ↥X.set ≃ ↥Y.set from e) a)
  map_id _ := Discrete.functor_ext fun _ => rfl
  map_comp _ _ := Discrete.functor_ext fun _ => rfl

abbrev El (X : Codes κ G) : Family G := X ⋙ decode κ
abbrev Dep (X : Codes κ G) := Codes κ (extend (El X))
abbrev sub (X : Codes κ G) (Y : Dep X) (r : H ⥤ G) : Dep (r ⋙ X) :=
  GProducts.Along (El X) r ⋙ Y

structure Label (κ : Cardinal.{u}) (C : Context.{u+1}) where
  name : C → ZFSet.{u}
  inj : Function.Injective name
  small : ∃ b ∈ ZFSet.vonNeumann κ.ord, ∀ a, name a ∈ b
  eq : ∀ {a b : C}, (a ⟶ b) → a = b
  thin : Quiver.IsThin C

abbrev Labels (κ : Cardinal.{u}) (A : Family G) := ∀ x, Label κ (A.obj x)
variable {A : Family G}

structure Normal (L : Labels κ A) where
  code : Codes κ G
  obj : ∀ x, (cats A).obj x ≃ (cats (El code)).obj x
  names : ∀ x a, ((obj x a : Discrete ↥(code.obj x).set).as).val = (L x).name a
  action : ∀ {x y} (f : x ⟶ y) a,
    (GProducts.act (El code) f).obj (obj x a) = obj y ((GProducts.act A f).obj a)
  iso : A ≅ El code
  iso_obj : ∀ x a, (show A.obj x ⥤ (El code).obj x from iso.hom.app x).obj a = obj x a
  terms : Section A ≃ Section (El code)
  term_obj : ∀ s x, (terms s).obj x = obj x (s.obj x)

abbrev pullLabel (L : Labels κ A) (r : H ⥤ G) : Labels κ (reindex A r) :=
  fun x => L (r.obj x)

def Expected.universeTerms : Prop := ∀ (κ : Cardinal.{u}) (G : Context.{u+1}),
  ∃ e : Codes κ G ≃ Section (universeFamily κ G),
    (∀ X x, (e X).obj x = X.obj x) ∧
    ∀ X {x y : G} (f : x ⟶ y), (e X).map f ≍ X.map f

def Expected.normalize : Prop :=
  ∃ N : ∀ {κ : Cardinal.{u}} {G : Context.{u+1}} {A : Family G}
    (L : Labels κ A), Normal L,
  ∀ {κ : Cardinal.{u}} {G H : Context.{u+1}} {A : Family G}
    (L : Labels κ A) (r : H ⥤ G),
    (N (pullLabel L r)).code = r ⋙ (N L).code ∧
    El (N (pullLabel L r)).code = reindex (El (N L).code) r ∧
    (∀ s, (N (pullLabel L r)).terms (restrict s r) ≍ restrict ((N L).terms s) r) ∧
    (∀ s, (N L).terms.symm ((N L).terms s) = s) ∧
    (∀ t, (N L).terms ((N L).terms.symm t) = t) ∧
    (∀ {T : Type (u+1)} (e : T ≃ Section A),
      (∀ t, e.symm ((N L).terms.symm ((N L).terms (e t))) = t) ∧
      ∀ s, (N L).terms (e (e.symm ((N L).terms.symm s))) = s) ∧
    ∀ {B : Family H} (M : Labels κ B), B = reindex A r → M ≍ pullLabel L r →
      (N M).code = r ⋙ (N L).code ∧ El (N M).code = reindex (El (N L).code) r ∧
      ∀ s t, t ≍ restrict s r → (N M).terms t ≍ restrict ((N L).terms s) r

abbrev sl (X : Codes κ G) (Y : Dep X) := GSums.Laws (El X) (El Y)
abbrev rawSum (X : Codes κ G) (Y : Dep X) (l : sl X Y) :=
  GSums.sum (El X) (El Y) l
abbrev rawPi (X : Codes κ G) (Y : Dep X) (l : GProducts.Strict.{u+1}) :=
  GProducts.product l (El Y)

def Expected.sums : Prop := ∀ {κ : Cardinal.{u}}, κ.IsInaccessible →
  ∃ l : ∀ {G : Context.{u+1}} (X : Codes κ G) (Y : Dep X), sl X Y,
  ∃ L : ∀ {G : Context.{u+1}} (X : Codes κ G) (Y : Dep X),
    Labels κ (rawSum X Y (l X Y)),
  ∀ {G H : Context.{u+1}} (X : Codes κ G) (Y : Dep X) (r : H ⥤ G),
    (∀ x (p : Ext (GSums.vert (El X) (El Y) x)),
      (L X Y x).name p = ZFSet.pair
        (show Discrete ↥(X.obj x).set from p.base).as.val
        (show Discrete ↥(Y.obj ⟨x,p.base⟩).set from p.fiber).as.val) ∧
    rawSum (r ⋙ X) (sub X Y r) (l _ _) = reindex (rawSum X Y (l X Y)) r ∧
    L (r ⋙ X) (sub X Y r) ≍ pullLabel (L X Y) r

def Expected.products : Prop := ∀ {κ : Cardinal.{u}}, κ.IsInaccessible →
  ∃ l : GProducts.Strict.{u+1},
  ∃ L : ∀ {G : Context.{u+1}} (X : Codes κ G) (Y : Dep X),
    Labels κ (rawPi X Y l),
  ∀ {G H : Context.{u+1}} (X : Codes κ G) (Y : Dep X) (r : H ⥤ G),
    (∀ x (s : Section (GProducts.Fib (El Y) x)),
      (L X Y x).name s = SetFamilies.graph (X.obj x).set fun a =>
        (show Discrete ↥(Y.obj ⟨x,Discrete.mk a⟩).set from s.obj (Discrete.mk a)).as.val) ∧
    rawPi (r ⋙ X) (sub X Y r) l = reindex (rawPi X Y l) r ∧
    L (r ⋙ X) (sub X Y r) ≍ pullLabel (L X Y) r

def Expected.identities : Prop := ∀ {κ : Cardinal.{u}}, κ.IsInaccessible →
  ∃ L : ∀ {G : Context.{u+1}} (X : Codes κ G) (a b : Section (El X)),
    Labels κ (GIdentity.identity a b),
  ∀ {G H : Context.{u+1}} (X : Codes κ G) (a b : Section (El X)) (r : H ⥤ G),
    (∀ x p, (L X a b x).name p = ∅) ∧
    GIdentity.identity (restrict a r) (restrict b r) = reindex (GIdentity.identity a b) r ∧
    L (r ⋙ X) (restrict a r) (restrict b r) ≍ pullLabel (L X a b) r

end
end PC2D1.FND04.GCodes
