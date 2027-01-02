import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GProducts

open CategoryTheory CategoryTheory.Functor
universe u
namespace PC2D1.FND04.GProducts
open GContext
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {G H K : Context.{u}} {A : Family G}

theorem sec_ext {s t : Section A} (h : ∀ x, s.obj x = t.obj x)
    (k : ∀ {x y} (f : x ⟶ y), s.map f =
      eqToHom (congrArg (act A f).obj (h x)) ≫ t.map f ≫ eqToHom (h y).symm) : s = t := by
  cases s; cases t
  dsimp at h k
  cases funext h
  simp at k
  congr; funext x y f; exact k f

theorem comp_cast {s t : Section A} (e : s = t) (x : G) :
    Component.app (eqToHom e) x = eqToHom (by cases e; rfl) := by cases e; rfl

namespace Change
variable {C : Family G} {D : Family H} {E : Family K}
def unit (C : Family G) : Change C C := ⟨𝟭 _, 𝟙 _⟩
def mul (p : Change C D) (q : Change D E) : Change C E :=
  ⟨q.R ⋙ p.R, whiskerLeft q.R p.L ≫ q.L⟩

theorem ext {p q : Change C D} (h : p.R = q.R)
    (k : ∀ x, p.out x = (act C (eqToHom (Functor.congr_obj h x))) ⋙ q.out x) : p = q := by
  cases p; cases q
  dsimp at h
  subst h
  congr 1
  apply NatTrans.ext
  funext x
  specialize k x
  simp [act] at k
  exact k

theorem send_unit (C : Family G) : (unit C).send = 𝟭 _ := by
  have h (s : Section C) : (unit C).push s = s := by
    refine sec_ext ?_ ?_
    · intro; rfl
    intros
    change eqToHom _ ≫ s.map _ = _
    simp [unit]
  refine CategoryTheory.Functor.ext h ?_
  intro s t m
  apply Component.ext
  intro x
  change Component.app m x = Component.app (eqToHom (h s)) x ≫ Component.app m x ≫
    Component.app (eqToHom (h t).symm) x
  rw [comp_cast, comp_cast]
  simp

theorem send_mul (p : Change C D) (q : Change D E) :
    (p.mul q).send = p.send ⋙ q.send := by
  have h (s : Section C) : (p.mul q).push s = q.push (p.push s) := by
    refine sec_ext ?_ ?_
    · intro; rfl
    intros
    dsimp only [push, mul, out, NatTrans.comp_app, whiskerLeft_app,
      Grpd.comp_eq_comp, Functor.comp_map]
    simp [eqToHom_map]
  refine CategoryTheory.Functor.ext h ?_
  intro s t m
  apply Component.ext
  intro x
  let a := (q.out x).map ((p.out (q.R.obj x)).map (Component.app m _))
  change a = Component.app (eqToHom (h s)) x ≫ a ≫ Component.app (eqToHom (h t).symm) x
  rw [comp_cast, comp_cast]
  simp; exact (Category.comp_id a).symm
end Change

structure Link {T : Context.{u}} (F : G ⥤ T) (J : H ⥤ T) where
  R : H ⥤ G
  d : R ⋙ F ⟶ J

namespace Link
variable {T : Context.{u}} {F : G ⥤ T} {J : H ⥤ T} {I : K ⥤ T}
def unit (F : G ⥤ T) : Link F F := ⟨𝟭 _, 𝟙 _⟩
def mul (p : Link F J) (q : Link J I) : Link F I :=
  ⟨q.R ⋙ p.R, whiskerLeft q.R p.d ≫ q.d⟩

theorem ext {p q : Link F J} (h : p.R = q.R)
    (k : ∀ x, p.d.app x = F.map (eqToHom (Functor.congr_obj h x)) ≫ q.d.app x) : p = q := by
  cases p; cases q
  dsimp at h
  subst h
  congr 1
  apply NatTrans.ext
  funext x
  specialize k x
  simp at k
  exact k

variable (B : Family T)
def changeB (p : Link F J) : Change (reindex B F) (reindex B J) :=
  ⟨p.R, whiskerRight p.d B⟩
theorem change_unit (F : G ⥤ T) : (unit F).changeB B = Change.unit _ := by
  refine Change.ext rfl ?_
  intro x
  change act B (𝟙 (F.obj x)) = act (reindex B F) (𝟙 x) ⋙ 𝟭 _
  simp [act]; rfl

theorem change_mul (p : Link F J) (q : Link J I) :
    (p.mul q).changeB B = (p.changeB B).mul (q.changeB B) := by
  refine Change.ext rfl ?_
  intro x
  change act B (p.d.app (q.R.obj x) ≫ q.d.app x) = act (reindex B F) (𝟙 _) ⋙
    act B (p.d.app (q.R.obj x)) ⋙ act B (q.d.app x)
  simp [act]; rfl

variable {B}
def edge (w : Section B) (p : Link F J) :
    (p.changeB B).push (restrict w F) ⟶ restrict w J :=
  ⟨fun x => w.map (p.d.app x), by
    intro x y h
    have e := w.congr (p.d.naturality h)
    rw [w.map_comp, w.map_comp] at e
    dsimp only [Change.push, Change.out, changeB, whiskerRight_app, restrict, act, reindex,
      Functor.comp_map, Functor.comp_obj]
    simp only [Category.assoc, eqToHom_trans_assoc] at e ⊢
    rw [eqToHom_comp_iff] at e ⊢
    simpa using! e⟩
end Link

abbrev incl (A : Family G) (x : G) : A.obj x ⥤ extend A := inc A x
def path (A : Family G) {x y : G} (f : x ⟶ y) : Link (incl A x) (incl A y) :=
  ⟨back A f, ⟨hor A f, fun _ _ h => hor_nat f h⟩⟩

theorem path_id (A : Family G) (x : G) : path A (𝟙 x) = Link.unit _ := by
  have e : back A (𝟙 x) = 𝟭 _ := by simp [back, act]; rfl
  refine Link.ext e ?_
  intro a
  change hor A (𝟙 x) a = (inc A x).map (eqToHom _) ≫ 𝟙 _
  apply Grothendieck.ext _ _ (by simp [hor, inc, Grothendieck.ι])
  simp [hor, inc, Grothendieck.ι, eqToHom_map]

theorem path_mul (A : Family G) {x y z : G} (f : x ⟶ y) (g : y ⟶ z) :
    path A (f ≫ g) = (path A f).mul (path A g) := by
  have e : back A (f ≫ g) = back A g ⋙ back A f := by simp [back, act]
  refine Link.ext e ?_
  intro a
  change hor A (f ≫ g) a = (inc A x).map (eqToHom _) ≫ hor A f ((back A g).obj a) ≫ hor A g a
  apply Grothendieck.ext _ _ (by simp [hor, inc, Grothendieck.ι])
  simp [hor, inc, Grothendieck.ι, eqToHom_map]

theorem strict : Strict.{u} where
  unit {G A} B x := by
    change ((path A (𝟙 x)).changeB B).send = _
    rw [path_id, Link.change_unit, Change.send_unit]
  mul {G A} B x y z f g := by
    change ((path A (f ≫ g)).changeB B).send = _
    rw [path_mul, Link.change_mul, Change.send_mul]
    rfl

theorem app_comp {s t v : Section A} (m : s ⟶ t) (n : t ⟶ v) (x : G) :
    Component.app (m ≫ n) x = Component.app m x ≫ Component.app n x := rfl

namespace Link
variable {T : Context.{u}} {F : G ⥤ T} {J : H ⥤ T} {I : K ⥤ T} {B : Family T}
theorem edge_eq (w : Section B) {p q : Link F J} (h : p = q) :
    p.edge w = eqToHom (by cases h; rfl) ≫ q.edge w := by cases h; simp

theorem edge_unit (w : Section B) (F : G ⥤ T) :
    (unit F).edge w = eqToHom (by rw [change_unit]; exact Functor.congr_obj (Change.send_unit _) _) := by
  apply Component.ext
  intro x
  rw [comp_cast]
  exact w.map_id _

theorem edge_mul (w : Section B) (p : Link F J) (q : Link J I) :
    (p.mul q).edge w = eqToHom (by
      rw [change_mul]; exact Functor.congr_obj (Change.send_mul _ _) _) ≫
      (q.changeB B).send.map (p.edge w) ≫ q.edge w := by
  apply Component.ext
  intro x
  rw [app_comp, comp_cast]
  exact w.map_comp _ _
end Link

variable {B : Family (extend A)}
def abstractTerm (w : Section B) : Section (product strict B) where
  obj x := restrict w (incl A x)
  map f := (path A f).edge w
  map_id x := by
    rw [Link.edge_eq w (path_id A x), Link.edge_unit]
    exact eqToHom_trans _ _
  map_comp f g := by
    rw [Link.edge_eq w (path_mul A f g), Link.edge_mul, eqToHom_trans_assoc]
    rfl

namespace Link
variable {T : Context.{u}} {F : G ⥤ T} {J : H ⥤ T} {I : K ⥤ T} {D : Family T}
variable {s : Section (reindex D F)} {t : Section (reindex D J)} {v : Section (reindex D I)}

def graph (s : Section (reindex D F)) : G ⥤ Ext D := pair D ⟨F,s⟩
abbrev Over (p : Link F J) (s : Section (reindex D F)) (t : Section (reindex D J)) :=
  (p.changeB D).push s ⟶ t

def bar (p : Link F J) (m : p.Over s t) : p.R ⋙ graph s ⟶ graph t where
  app x := ⟨p.d.app x, Component.app m x⟩
  naturality {x y} f := by
    apply Grothendieck.ext _ _ (p.d.naturality f)
    have e := Component.naturality m f
    dsimp only [Change.push] at e
    rw [Category.assoc, eqToHom_comp_iff] at e
    dsimp only [graph, pair, Functor.comp_map, Grothendieck.comp_fiber]
    simp only [eqToHom_trans_assoc]
    rw [eqToHom_comp_iff]
    simpa using! e

def Rel (p : Link F J) (m : p.Over s t) {a : G} {b : H}
    (i : F.obj a ⟶ J.obj b) (j : (graph s).obj a ⟶ (graph t).obj b) : Prop :=
  ∃ h : a ⟶ p.R.obj b, i = F.map h ≫ p.d.app b ∧ j = (graph s).map h ≫ (p.bar m).app b

theorem rel_eq {p q : Link F J} (e : p = q) {m : p.Over s t} {n : q.Over s t}
    (em : m = eqToHom (by cases e; rfl) ≫ n) {a : G} {b : H}
    {i : F.obj a ⟶ J.obj b} {j : (graph s).obj a ⟶ (graph t).obj b} :
    p.Rel m i j ↔ q.Rel n i j := by
  subst e
  simp at em
  subst m
  rfl

theorem rel_mul {p : Link F J} {q : Link J I} {m : p.Over s t} {n : q.Over t v}
    {a : G} {b : H} {c : K}
    {i : F.obj a ⟶ J.obj b} {j : (graph s).obj a ⟶ (graph t).obj b}
    {k : J.obj b ⟶ I.obj c} {l : (graph t).obj b ⟶ (graph v).obj c}
    (hi : p.Rel m i j) (hk : q.Rel n k l) :
    (p.mul q).Rel (s := s) (t := v) (eqToHom (by
      rw [change_mul]; exact Functor.congr_obj (Change.send_mul _ _) _
      ) ≫ (q.changeB D).send.map m ≫ n) (i ≫ k) (j ≫ l) := by
  obtain ⟨h,rfl,rfl⟩ := hi
  obtain ⟨g,rfl,rfl⟩ := hk
  refine ⟨h ≫ p.R.map g, ?_, ?_⟩
  · simp only [mul, Functor.map_comp, NatTrans.comp_app, whiskerLeft_app, Category.assoc]
    rw [← Category.assoc (p.d.app b), ← p.d.naturality g]
    rw [Category.assoc]; rfl
  · rw [Category.assoc, ← Category.assoc ((p.bar m).app b), ← (p.bar m).naturality g,
        Functor.map_comp, Functor.comp_map, Category.assoc, Category.assoc]
    congr 1
    congr 1
    refine Grothendieck.ext _ _ (by rfl) ?_
    dsimp only [Grothendieck.comp_fiber, bar]
    rw [app_comp, comp_cast]
    simp
    rfl
end Link

variable (s : Section (product strict B))
abbrev part (x : G) : Section (Fib B x) := s.obj x
abbrev point (X : Ext A) : Ext B := (Link.graph (part s X.base)).obj X.fiber
abbrev Fits {X Y : Ext A} (f : X ⟶ Y) (j : point s X ⟶ point s Y) : Prop :=
  (path A f.base).Rel (s := part s X.base) (t := part s Y.base)
    (a := X.fiber) (b := Y.fiber) (s.map f.base) f j

theorem fits_mul {X Y Z : Ext A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {j : point s X ⟶ point s Y} {k : point s Y ⟶ point s Z}
    (e : Fits s f j) (d : Fits s g k) : Fits s (f ≫ g) (j ≫ k) := by
  refine (Link.rel_eq (path_mul A f.base g.base) ?_).mpr (Link.rel_mul e d)
  rw [eqToHom_trans_assoc]
  exact s.map_comp _ _

theorem fits_id (X : Ext A) : Fits s (𝟙 X) (𝟙 _) := by
  let a := part s X.base
  have h : ((Link.unit (incl A X.base)).changeB B).push a = a := by
    rw [Link.change_unit]; exact Functor.congr_obj (Change.send_unit _) _
  refine (Link.rel_eq (path_id A X.base) (n := eqToHom h) ?_).mpr ?_
  · rw [eqToHom_trans]; exact s.map_id _
  · refine ⟨𝟙 _, ?_, ?_⟩
    · rw [CategoryTheory.Functor.map_id]; exact (Category.id_comp _).symm
    · rw [CategoryTheory.Functor.map_id, Category.id_comp]
      refine Grothendieck.ext _ _ (by rfl) ?_
      dsimp only [Link.bar, Grothendieck.id_fiber]
      rw [comp_cast]; simp

theorem vertical_factor {x : G} {a b : A.obj x}
    (f : (inc A x).obj a ⟶ (inc A x).obj b) (e : f.base = 𝟙 x) :
    ∃ h : a ⟶ b, (inc A x).map h = f := by
  refine ⟨eqToHom (by
    change a = (act A f.base).obj a
    rw [e]; have w : act A (𝟙 x) = 𝟭 _ := congrArg Cat.Hom.toFunctor ((cats A).map_id x)
    rw [w]; rfl) ≫ f.fiber, ?_⟩
  refine Grothendieck.ext _ _ e.symm ?_
  simp [inc, Grothendieck.ι]

theorem factor {X Y : Ext A} (f : X ⟶ Y) :
    ∃ h : X.fiber ⟶ (back A f.base).obj Y.fiber,
      f = (incl A X.base).map h ≫ hor A f.base Y.fiber := by
  let d := hor A f.base Y.fiber
  let := extensionGroupoid A
  have e : (f ≫ inv d).base = 𝟙 X.base := by
    have w := (proj A).map_inv d
    change (inv d).base = inv f.base at w
    rw [Grothendieck.comp_base, w, IsIso.hom_inv_id]
  obtain ⟨h,hh⟩ := vertical_factor (A := A) (a := X.fiber)
    (b := (back A f.base).obj Y.fiber) (f ≫ inv d) e
  exact ⟨h, by change f = (inc A X.base).map h ≫ d; rw [hh, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]⟩

theorem unique_fit {X Y : Ext A} {f : X ⟶ Y} {j k : point s X ⟶ point s Y}
    (e : Fits s f j) (d : Fits s f k) : j = k := by
  obtain ⟨h,hh,rfl⟩ := e
  obtain ⟨g,hg,rfl⟩ := d
  have w := (cancel_mono _).mp (hh.symm.trans hg)
  have u : h = g := (Grothendieck.ι (cats A) X.base).map_injective w
  rw [u]

theorem evaluation_exists {X Y : Ext A} (f : X ⟶ Y) :
    ∃ j : point s X ⟶ point s Y, Fits s f j ∧ j.base = f := by
  obtain ⟨h,hh⟩ := factor f
  exact ⟨_, ⟨h, hh, rfl⟩, hh.symm⟩

def evaluate : Ext A ⥤ Ext B where
  obj := point s
  map f := (evaluation_exists s f).choose
  map_id X := unique_fit s (evaluation_exists s _).choose_spec.1 (fits_id s X)
  map_comp f g := unique_fit s (evaluation_exists s _).choose_spec.1
    (fits_mul s (evaluation_exists s f).choose_spec.1 (evaluation_exists s g).choose_spec.1)

theorem eval_fits {X Y : Ext A} (f : X ⟶ Y) : Fits s f ((evaluate s).map f) :=
  (evaluation_exists s f).choose_spec.1

theorem eval_base {X Y : Ext A} (f : X ⟶ Y) : ((evaluate s).map f).base = f :=
  (evaluation_exists s f).choose_spec.2

def expand : Section B where
  obj X := (point s X).fiber
  map f := eqToHom (by rw [eval_base]; rfl) ≫ ((evaluate s).map f).fiber
  map_id X := by
    rw [Grothendieck.congr ((evaluate s).map_id X), Grothendieck.id_fiber]
    simp
  map_comp f g := by
    rw [Grothendieck.congr ((evaluate s).map_comp f g), Grothendieck.comp_fiber]
    have e := Functor.congr_hom (congrArg (act B) (eval_base s g)) ((evaluate s).map f).fiber
    dsimp only [act, Functor.comp_map] at e
    simp [eqToHom_map, e]

theorem expand_map {X Y : Ext A} (f : X ⟶ Y)
    (k : (act B f).obj (expand s |>.obj X) ⟶ (expand s).obj Y)
    (e : Fits s f ⟨f,k⟩) : (expand s).map f = k := by
  have h := unique_fit s (eval_fits s f) e
  dsimp only [expand]
  rw [Grothendieck.congr h]
  simp

theorem expand_abstract (w : Section B) : expand (abstractTerm w) = w := by
  refine sec_ext ?_ ?_
  · intro; rfl
  intro X Y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply expand_map
  obtain ⟨h,hh⟩ := factor (A := A) f
  refine ⟨h,hh,?_⟩
  exact (congrArg (argument w).map hh).trans ((argument w).map_comp _ _)

theorem eval_vertical (x : G) {a b : A.obj x} (h : a ⟶ b) :
    (expand s).map ((inc A x).map h) = (part s x).map h := by
  apply expand_map
  let t := part s x
  have e : ((Link.unit (incl A x)).changeB B).push t = t := by
    rw [Link.change_unit]; exact Functor.congr_obj (Change.send_unit _) _
  refine (Link.rel_eq (path_id A x) (n := eqToHom e) ?_).mpr ?_
  · rw [eqToHom_trans]; exact s.map_id _
  · refine ⟨h, (Category.comp_id _).symm, ?_⟩
    have u : ((Link.unit (incl A x)).bar (s := t) (t := t) (eqToHom e)).app b =
        𝟙 ((Link.graph t).obj b) := by
      refine Grothendieck.ext _ _ (by rfl) ?_
      dsimp only [Link.bar, Grothendieck.id_fiber]
      rw [comp_cast]; simp
    erw [u, Category.comp_id]
    rfl

theorem eval_horizontal {x y : G} (f : x ⟶ y) (b : A.obj y) :
    (expand s).map (hor A f b) = Component.app (A := Fib B y) (s.map f) b := by
  apply expand_map
  refine ⟨𝟙 _, ?_, ?_⟩ <;> rw [CategoryTheory.Functor.map_id, Category.id_comp] <;> rfl

theorem abstract_expand : abstractTerm (expand s) = s := by
  refine sec_ext ?_ ?_
  · intro x
    change restrict (expand s) (incl A x) = part s x
    refine sec_ext ?_ ?_
    · intro; rfl
    intro a b h
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eval_vertical s x h
  intro x y f
  apply Component.ext (A := Fib B y)
  intro b
  rw [app_comp, app_comp, comp_cast, comp_cast]
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eval_horizontal s f b

def abstraction : Abstraction strict.{u} where
  curry B := ⟨abstractTerm, expand, expand_abstract, abstract_expand⟩
  vertical _ _ _ := rfl
  horizontal := by intros; rfl

theorem sec_heq {C D : Family G} (e : C = D) {a : Section C} {b : Section D}
    (h : ∀ x, HEq (a.obj x) (b.obj x))
    (k : ∀ {x y} (f : x ⟶ y), HEq (a.map f) (b.map f)) : HEq a b := by
  subst e
  cases a; cases b
  dsimp at h k
  cases funext (fun x => eq_of_heq (h x))
  simp at k
  apply heq_of_eq
  congr; funext x y f; exact k f

variable (r : H ⥤ G)
abbrev pulledInc (A : Family G) (x : H) : A.obj (r.obj x) ⥤ extend A :=
  incl (reindex A r) x ⋙ Along A r

theorem pulledInc_eq (A : Family G) (x : H) : pulledInc r A x = incl A (r.obj x) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro; rfl
  intro a b h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Grothendieck.ext _ _ (r.map_id x) ?_
  change eqToHom _ ≫ (eqToHom _ ≫ h) = eqToHom _ ≫ h
  rw [eqToHom_trans_assoc]

def pulledPath {x y : H} (f : x ⟶ y) :
    Link (pulledInc r A x) (pulledInc r A y) :=
  ⟨back (reindex A r) f, whiskerRight (path (reindex A r) f).d (Along A r)⟩

theorem compareLinks {T : Context.{u}} {F F' : G ⥤ T} {J J' : H ⥤ T}
    (D : Family T) (p : Link F J) (q : Link F' J') (a : F = F') (b : J = J') (e : p.R = q.R)
    (h : ∀ x, p.d.app x = eqToHom (Functor.congr_obj a _) ≫
      F'.map (eqToHom (Functor.congr_obj e x)) ≫ q.d.app x ≫
      eqToHom (Functor.congr_obj b x).symm) :
    HEq (p.changeB D).send (q.changeB D).send ∧
    ∀ w : Section D, HEq (p.edge w) (q.edge w) := by
  subst a; subst b
  have z : p = q := by
    refine Link.ext e ?_
    intro x
    simpa using h x
  subst z
  exact ⟨HEq.rfl, fun _ => HEq.rfl⟩

theorem comparePaths (B : Family (extend A)) {x y : H} (f : x ⟶ y) :
    HEq ((pulledPath (A := A) r f).changeB B).send ((path A (r.map f)).changeB B).send ∧
    ∀ w : Section B, HEq ((pulledPath r f).edge w) ((path A (r.map f)).edge w) := by
  have e : back (reindex A r) f = back A (r.map f) :=
    congrArg (act A) (r.map_inv f)
  refine compareLinks B _ _ (pulledInc_eq r A x) (pulledInc_eq r A y) e ?_
  intro b
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (lift A r).map (hor (reindex A r) f b) =
    (inc A (r.obj x)).map (eqToHom _) ≫ hor A (r.map f) b
  refine Grothendieck.ext _ _ (Category.id_comp (r.map f)).symm ?_
  simp [Grothendieck.pre, inc, Grothendieck.ι, hor, eqToHom_map]

theorem product_reindex (B : Family (extend A)) :
    product strict (reindex B (Along A r)) = reindex (product strict B) r := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    exact congrArg (fun F : A.obj (r.obj x) ⥤ extend A => Grpd.of (Section (reindex B F)))
      (pulledInc_eq r A x)
  intro x y f
  have e := (comparePaths r B f).1
  exact (conj_eqToHom_iff_heq' _ _ _ _).mpr e

theorem abstract_reindex (w : Section B) :
    HEq (abstractTerm (restrict w (Along A r))) (restrict (abstractTerm w) r) := by
  apply sec_heq (product_reindex r B)
  · intro x
    exact (show HEq (restrict w (pulledInc r A x)) (restrict w (incl A (r.obj x))) from by
      rw [pulledInc_eq])
  · intro x y f
    exact (comparePaths r B f).2 w

theorem products : Expected.{u} := by
  refine ⟨strict, abstraction, ?_⟩
  intro G H A B r
  refine ⟨product_reindex r B, fun w => abstract_reindex r w, ?_, ?_, ?_⟩
  · intro w a
    unfold application
    rw [Equiv.symm_apply_apply]
  · intro t
    exact Equiv.apply_symm_apply _ _
  · intro s t h a
    obtain ⟨w,rfl⟩ := (abstraction.curry B).surjective s
    have e : t = abstraction.curry (reindex B (Along A r)) (restrict w (Along A r)) :=
      eq_of_heq (h.trans (abstract_reindex r w).symm)
    subst t
    unfold application
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
end
end PC2D1.FND04.GProducts
