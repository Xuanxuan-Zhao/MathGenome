import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.IdToEquiv

open CategoryTheory
universe u
namespace PC2D1.FND04.GUnivalence
open GContext GCodes GProducts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A discrete groupoid, before any relabeling of its objects. -/
structure D where
  C : Context.{u}
  sep : ∀ {x y : C}, (x ⟶ y) → x = y
  thin : Quiver.IsThin C

def disc (T : Type u) : D.{u} :=
  ⟨Grpd.of (Discrete T), fun f => Discrete.ext f.1, fun _ _ => inferInstanceAs
    (Subsingleton (Discrete.mk _ ⟶ Discrete.mk _))⟩

variable (A : D.{u}) (B : A.C → D.{u})

def fam : Family A.C where
  obj x := (B x).C
  map f := eqToHom (congrArg (fun x => (B x).C) (A.sep f))
  map_id _ := rfl
  map_comp _ _ := by simp

theorem forced (x : A.C) (f : x ⟶ x) : f = 𝟙 x :=
  @Subsingleton.elim _ (A.thin _ _) _ _

theorem uniqueAction (F : Family A.C) (h : ∀ x, F.obj x = (B x).C) : F = fam A B := by
  refine CategoryTheory.Functor.ext h ?_
  intro x y f
  obtain rfl := A.sep f
  rw [forced A x f, F.map_id, CategoryTheory.Functor.map_id]
  simp

def sumD : D.{u} where
  C := extend (fam A B)
  sep := by
    rintro ⟨x,a⟩ ⟨y,b⟩ f
    have e : x = y := A.sep f.base
    subst y
    have h := f.fiber
    change (act (fam A B) f.base).obj a ⟶ b at h
    rw [forced A x f.base] at h
    have t : a = b := (B x).sep h
    cases t
    rfl
  thin := by
    intro x y
    constructor
    intro f g
    apply Grothendieck.ext _ _ (@Subsingleton.elim _ (A.thin _ _) f.base g.base)
    exact @Subsingleton.elim _ ((B y.base).thin _ _) _ _

theorem secExt {s t : Section (fam A B)} (e : ∀ x, s.obj x = t.obj x) : s = t := by
  cases s; cases t
  cases funext e
  congr
  funext x y f
  exact @Subsingleton.elim _ ((B y).thin _ _) _ _

def piD : D.{u} where
  C := Grpd.of (Section (fam A B))
  sep := fun m => secExt A B fun x => (B x).sep (Component.app m x)
  thin := fun _ _ => ⟨fun _ _ => Component.ext fun x =>
    @Subsingleton.elim _ ((B x).thin _ _) _ _⟩

def sec (b : ∀ x, (B x).C) : Section (fam A B) where
  obj := b
  map {x y} f := by
    obtain rfl := A.sep f
    rw [forced A x f]
    exact 𝟙 _
  map_id x := @Subsingleton.elim _ ((B x).thin _ _) _ _
  map_comp _ _ := @Subsingleton.elim _ ((B _).thin _ _) _ _

def paths (x y : A.C) := disc (x ⟶ y)
def contr := sumD A fun c => piD A fun z => paths A c z
variable (T : D.{u})
def fiber (f : A.C → T.C) (y : T.C) := sumD A fun x => paths T (f x) y
def ise (f : A.C → T.C) := piD T fun y => contr (fiber A T f y)
def maps := piD A fun _ => T
def eval (s : (maps A T).C) (x : A.C) : T.C :=
  (show Section (fam A (fun _ => T)) from s).obj x
def eqvs := sumD (maps A T) fun s => ise A T (eval A T s)
def underlying (e : (eqvs A T).C) := eval A T e.base

variable {κ : Cardinal.{u}} {G : Context.{u+1}}
def decoded (X : Code κ) : D.{u+1} := disc ↥X.set
def codePaths (X Y : Code κ) : D.{u+1} := disc (X ⟶ Y)
def E (X Y : Code κ) := eqvs (decoded X) (decoded Y)
def run (X Y : Code κ) (e : (E X Y).C) (x : ↥X.set) : ↥Y.set :=
  (show Discrete ↥Y.set from underlying (decoded X) (decoded Y) e (Discrete.mk x)).as

abbrev Classifier (κ : Cardinal.{u}) :=
  ∀ X Y : Code κ, (X ⟶ Y) ≃ (E X Y).C
def Correct (q : Classifier κ) : Prop :=
  ∀ X Y p x, run X Y (q X Y p) x = (show ↥X.set ≃ ↥Y.set from p) x

def idMap (q : Classifier κ) (X Y : Code κ) (p : (codePaths X Y).C) :=
  q X Y (show Discrete (X ⟶ Y) from p).as
def witness (q : Classifier κ) (X Y : Code κ) :=
  ise (codePaths X Y) (E X Y) (idMap q X Y)

open GIdentity in
def ends (a : Section (universeFamily κ G)) : Codes κ (Based a) where
  obj z := z.base.fiber
  map f := f.base.fiber
  map_id _ := by rfl
  map_comp _ _ := by change eqToHom _ ≫ _ = _; rw [eqToHom_refl, Category.id_comp]; rfl

open GIdentity in
def Expected.transport : Prop :=
  ∀ {κ : Cardinal.{u}} {G : Context.{u+1}} (a : Section (universeFamily κ G))
    (z : Based a) (x : ↥(show Code κ from a.obj z.base.base).set),
    (GProducts.act (El (ends a)) (step a z)).obj (Discrete.mk x) =
      Discrete.mk ((show ↥(show Code κ from a.obj z.base.base).set ≃
        ↥((ends a).obj z).set from endpoint a z) x)

def Expected.classification : Prop :=
  ∀ κ : Cardinal.{u}, ∃ q : Classifier κ, Correct q ∧
    ∀ X Y : Code κ, Quiver.IsThin (E X Y).C ∧
      ∀ e e' : (E X Y).C, (e ⟶ e') → e = e'

/-- The equivalence motive along based paths, with the initial code fixed.
Its action on the underlying maps is postcomposition. -/
def Expected.induction : Prop :=
  ∀ {κ : Cardinal.{u}} (q : Classifier κ), Correct q →
  ∀ {G : Context.{u+1}} (a : Section (universeFamily κ G)),
  ∃ M : Family (GIdentity.Based a),
  ∃ h : ∀ z, M.obj z = (E (a.obj z.base.base) ((ends a).obj z)).C,
    (∀ {z t : GIdentity.Based a} (w : z ⟶ t) (p : a.obj z.base.base ⟶ (ends a).obj z),
      (GProducts.act M w).obj
        (cast (congrArg (fun C : Context.{u+1} => (C : Type (u+1))) (h z)).symm (q _ _ p)) =
      cast (congrArg (fun C : Context.{u+1} => (C : Type (u+1))) (h t)).symm
        (q _ _ (GIdentity.act (restrict a (H := GIdentity.Based a) (GIdentity.forgetPath a))
          (restrict (GIdentity.variableTerm (universeFamily κ G)) (H := GIdentity.Based a)
            (proj (GIdentity.paths a))) w p))) ∧
    (∀ z (p : a.obj z.base.base ⟶ a.obj z.base.base),
      (GProducts.act M (GIdentity.step a z)).obj
        (cast (congrArg (fun C : Context.{u+1} => (C : Type (u+1))) (h ((GIdentity.incl a).obj z.base.base))).symm (q _ _ p)) =
      cast (congrArg (fun C : Context.{u+1} => (C : Type (u+1))) (h z)).symm (q _ _ (p ≫ GIdentity.endpoint a z))) ∧
    ∃ d : Section (reindex M (GIdentity.incl a)),
      (∀ x, d.obj x = cast (congrArg (fun C : Context.{u+1} => (C : Type (u+1))) (h ((GIdentity.incl a).obj x))).symm
        (q _ _ (𝟙 (a.obj x)))) ∧
      ∀ z, (GIdentity.elim a M d).obj z =
        cast (congrArg (fun C : Context.{u+1} => (C : Type (u+1))) (h z)).symm (q _ _ (GIdentity.endpoint a z))

def Expected.univalence : Prop :=
  ∀ {κ : Cardinal.{u}} (q : Classifier κ), Correct q →
    (∀ X Y : Code κ, ∀ e : (E X Y).C,
      Nonempty (Unique (contr (fiber (codePaths X Y) (E X Y) (idMap q X Y) e)).C)) ∧
    ∀ {G : Context.{u+1}} (X Y : Codes κ G),
      (∃ W : Family G, ∀ x, W.obj x = (witness q (X.obj x) (Y.obj x)).C) ∧
      ∀ W : Family G, (∀ x, W.obj x = (witness q (X.obj x) (Y.obj x)).C) →
        Nonempty (Unique (Section W))
end
end PC2D1.FND04.GUnivalence
