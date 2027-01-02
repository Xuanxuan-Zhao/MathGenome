import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GSums

open CategoryTheory CategoryTheory.Functor
universe u
namespace PC2D1.FND04.GSums
open GContext
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {G H : Context.{u}} (A : Family G) (B : Family (extend A))
set_option maxHeartbeats 1200000
open Grothendieck

private theorem homHE {C : Type u} [Category.{u} C] {F F' : C ⥤ Cat.{u,u}}
    {X Y : Grothendieck F} {X' Y' : Grothendieck F'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (e : F = F') (a : X ≍ X') (b : Y ≍ Y')
    (c : f.base ≍ g.base) (d : f.fiber ≍ g.fiber) : f ≍ g := by
  subst F'
  cases a
  cases b
  cases f with | mk i j =>
    cases g with | mk k l =>
      change i ≍ k at c
      cases c
      change j ≍ l at d
      cases d
      rfl

private theorem pushEq {C D : Type u} [Category.{u} C] [Category.{u} D]
    {V : C ⥤ Cat.{u,u}} {W : D ⥤ Cat.{u,u}} {F F' : C ⥤ D}
    (α : V ⟶ F ⋙ W) (β : V ⟶ F' ⋙ W) (e : F = F')
    (h : ∀ x, α.app x ≍ β.app x) :
    Grothendieck.map α ⋙ pre W F = Grothendieck.map β ⋙ pre W F' := by
  subst F'
  have : α = β := NatTrans.ext (funext fun x => eq_of_heq (h x))
  rw [this]

private theorem mapped {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z} (e : Y = Z) (h : f ≍ g) :
    F.map f ≍ F.map g := by subst Z; cases h; rfl

abbrev hor {x y : G} (f : x ⟶ y) := Grothendieck.ιNatTrans (F := cats A) f

private theorem idHE {C : Type*} [Category* C] {a b : C} (h : a = b) : 𝟙 a ≍ 𝟙 b := by subst b; rfl

theorem laws : Laws A B where
  unit x := by
    have e : move A (𝟙 x) = 𝟭 _ := congrArg Cat.Hom.toFunctor ((cats A).map_id x)
    refine (pushEq (W := cats (vert A B x)) (horizontal A B (𝟙 x))
      (F' := 𝟭 _) (𝟙 (cats (vert A B x))) e ?_).trans ?_
    intro a
    change (cats B).map ((hor A (𝟙 x)).app a) ≍ 𝟙 ((cats B).obj _)
    rw [← (cats B).map_id]
    apply mapped
    · exact congrArg (ι (cats A) x).obj (Functor.congr_obj e a)
    · apply homHE rfl HEq.rfl (heq_of_eq (congrArg (ι (cats A) x).obj (Functor.congr_obj e a))) HEq.rfl
      rw [id_fiber]
      exact (eqToHom_heq_id_dom _ _ _).symm
    exact Grothendieck.map_id_eq (F := cats (vert A B x))
  mul {x y z} f g := by
    have e : move A (f ≫ g) = move A f ⋙ move A g :=
      congrArg Cat.Hom.toFunctor ((cats A).map_comp f g)
    let α := horizontal A B f
    let β := whiskerLeft (move A f) (horizontal A B g)
    refine (pushEq (W := cats (vert A B z)) (horizontal A B (f ≫ g))
      (α ≫ β) e ?_).trans ?_
    · intro a
      change (cats B).map ((hor A (f ≫ g)).app a) ≍
        (cats B).map ((hor A f).app a) ≫ (cats B).map ((hor A g).app ((move A f).obj a))
      rw [← Functor.map_comp]
      have q := congrArg (ι (cats A) z).obj (Functor.congr_obj e a)
      apply mapped _ q
      apply homHE rfl HEq.rfl (heq_of_eq q) HEq.rfl
      rw [comp_fiber]
      simp only [hor, ιNatTrans_app_fiber, ιNatTrans_app_base, map_id, Category.id_comp]
      symm
      exact (eqToHom_comp_heq _ _).trans (idHE (Functor.congr_obj e a).symm)
    · rw [Grothendieck.map_comp_eq]
      rfl

private theorem parts {C : Type u} [Category.{u} C] {F : C ⥤ Cat.{u,u}}
    {X X' Y : Grothendieck F} {f : X ⟶ Y} {g : X' ⟶ Y}
    (e : X = X') (h : f ≍ g) : f.base ≍ g.base ∧ f.fiber ≍ g.fiber := by
  subst X'; cases h; exact ⟨HEq.rfl, HEq.rfl⟩

private theorem strip {C : Type u} [Category.{u} C] {X Y Z : C}
    {f : X ⟶ Z} {g : Y ⟶ Z} (e : X = Y) : f = eqToHom e ≫ g ↔ f ≍ g := by
  simpa only [eqToHom_refl, Category.comp_id] using conj_eqToHom_iff_heq f g e rfl

private theorem factor {X Y : Ext A} (f : X ⟶ Y) :
    (hor A f.base).app X.fiber ≫ (ι (cats A) Y.base).map f.fiber = f := by
  apply Grothendieck.ext _ _ (Category.comp_id _)
  simp [hor]

abbrev S := sum A B (laws A B)
abbrev Fiber (x : G) := Ext (vert A B x)
abbrev edge {x y : G} {X : Fiber A B x} {Y : Fiber A B y}
    {f : x ⟶ y} (h : (action A B f).obj X ⟶ Y) :
    (⟨x,X.base⟩ : Ext A) ⟶ (⟨y,Y.base⟩ : Ext A) := ⟨f,h.base⟩

private theorem sourceEq {x y : G} {X : Fiber A B x} {Y : Fiber A B y}
    {f : x ⟶ y} (h : (action A B f).obj X ⟶ Y) :
    ((cats B).map (edge A B h)).toFunctor.obj X.fiber =
      ((cats (vert A B y)).map h.base).toFunctor.obj ((action A B f).obj X).fiber := by
  exact Functor.congr_obj (congrArg Cat.Hom.toFunctor
    (((cats B).congr_map (factor A (edge A B h)).symm).trans ((cats B).map_comp _ _))) _

abbrev sndMap {x y : G} {X : Fiber A B x} {Y : Fiber A B y}
    {f : x ⟶ y} (h : (action A B f).obj X ⟶ Y) :
    ((cats B).map (edge A B h)).toFunctor.obj X.fiber ⟶ Y.fiber :=
  eqToHom (sourceEq A B h) ≫ h.fiber

private theorem fiberComp {x y z : G} {X : Fiber A B x} {Y : Fiber A B y} {Z : Fiber A B z}
    {f : x ⟶ y} {g : y ⟶ z} (h : (action A B f).obj X ⟶ Y)
    (k : (action A B g).obj Y ⟶ Z) :
    ((action A B g).map h ≫ k).fiber ≍
    ((cats B).map (edge A B k)).toFunctor.map (sndMap A B h) ≫ sndMap A B k := by
  rw [comp_fiber, eqToHom_comp_heq_iff]
  let T := ((horizontal A B g).app Y.base).toFunctor
  let U := ((cats (vert A B z)).map k.base).toFunctor
  have e : ((cats B).map (edge A B k)).toFunctor = T ⋙ U :=
    congrArg Cat.Hom.toFunctor
      (((cats B).congr_map (factor A (edge A B k)).symm).trans ((cats B).map_comp _ _))
  simp only [action, Functor.comp_map, pre_map_fiber, Grothendieck.map_map_fiber,
    sndMap, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_comp_heq_iff, heq_eqToHom_comp_iff]
  exact heq_comp (Functor.congr_obj e.symm _) (Functor.congr_obj e.symm _) rfl
    (Functor.hcongr_hom e.symm h.fiber) (eqToHom_comp_heq _ _).symm

private theorem idParts {x : G} {X : Fiber A B x}
    (h : (action A B (𝟙 x)).obj X ⟶ X) :
    h ≍ 𝟙 X ↔ h.base ≍ 𝟙 X.base ∧ sndMap A B h ≍ 𝟙 X.fiber := by
  have e : (action A B (𝟙 x)).obj X = X := Functor.congr_obj ((laws A B).unit x) X
  have d : Hom.fiber (𝟙 X) ≍ 𝟙 X.fiber := by rw [id_fiber]; apply eqToHom_heq_id_cod
  have t : sndMap A B h ≍ h.fiber := eqToHom_comp_heq _ _
  constructor
  · intro q
    obtain ⟨a,b⟩ := parts e q
    exact ⟨a,t.trans (b.trans d)⟩
  · rintro ⟨a,b⟩
    exact homHE rfl (heq_of_eq e) HEq.rfl a (t.symm.trans (b.trans d.symm))

private theorem mulParts {x y z : G} {X : Fiber A B x} {Y : Fiber A B y} {Z : Fiber A B z}
    {f : x ⟶ y} {g : y ⟶ z} (h : (action A B f).obj X ⟶ Y)
    (k : (action A B g).obj Y ⟶ Z) (j : (action A B (f ≫ g)).obj X ⟶ Z) :
    j ≍ (action A B g).map h ≫ k ↔
      j.base ≍ (move A g).map h.base ≫ k.base ∧
      sndMap A B j ≍ ((cats B).map (edge A B k)).toFunctor.map (sndMap A B h) ≫ sndMap A B k := by
  have e := Functor.congr_obj ((laws A B).mul f g) X
  have d := fiberComp A B h k
  have t : sndMap A B j ≍ j.fiber := eqToHom_comp_heq _ _
  constructor
  · intro q
    obtain ⟨a,b⟩ := parts e q
    exact ⟨a,t.trans (b.trans d)⟩
  · rintro ⟨a,b⟩
    exact homHE rfl (heq_of_eq e) HEq.rfl a (t.symm.trans (b.trans d.symm))

private theorem stripId {C : Type u} [Category.{u} C] {X Y : C}
    {f : X ⟶ Y} (e : X = Y) : f = eqToHom e ↔ f ≍ 𝟙 Y := by
  simpa using strip (f := f) (g := 𝟙 Y) e

def first (s : Section (S A B)) : Section A where
  obj x := (s.obj x).base
  map f := (s.map f).base
  map_id x := (stripId _).2 (((idParts A B (s.map (𝟙 x))).1
    ((stripId _).1 (s.map_id x))).1)
  map_comp f g := (strip _).2 (((mulParts A B (s.map f) (s.map g) (s.map (f ≫ g))).1
    ((strip _).1 (s.map_comp f g))).1)

def unpack (s : Section (S A B)) : Pairs A B :=
  ⟨first A B s, {
    obj := fun x => (s.obj x).fiber
    map := fun f => sndMap A B (s.map f)
    map_id := fun x => (stripId _).2 (((idParts A B (s.map (𝟙 x))).1
      ((stripId _).1 (s.map_id x))).2)
    map_comp := fun f g => (strip _).2 (((mulParts A B (s.map f) (s.map g) (s.map (f ≫ g))).1
      ((strip _).1 (s.map_comp f g))).2) }⟩

abbrev point (p : Pairs A B) (x : G) : Fiber A B x := ⟨p.1.obj x,p.2.obj x⟩

def joinMap (p : Pairs A B) {x y : G} (f : x ⟶ y) :
    (action A B f).obj (point A B p x) ⟶ point A B p y :=
  ⟨p.1.map f, eqToHom (by
    have q := (cats B).congr_map (factor A ((graph A p.1).map f))
    exact Functor.congr_obj (congrArg Cat.Hom.toFunctor
      (((cats B).map_comp _ _).symm.trans q)) _) ≫ p.2.map f⟩

theorem sndJoin (p : Pairs A B) {x y : G} (f : x ⟶ y) :
    sndMap A B (joinMap A B p f) = p.2.map f := by
  unfold sndMap joinMap
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

def pack (p : Pairs A B) : Section (S A B) where
  obj := point A B p
  map := joinMap A B p
  map_id x := by
    apply (stripId _).2
    apply (idParts A B _).2
    rw [sndJoin]
    exact ⟨(stripId _).1 (p.1.map_id x), (stripId _).1 (p.2.map_id x)⟩
  map_comp f g := by
    apply (strip _).2
    apply (mulParts A B (joinMap A B p f) (joinMap A B p g) _).2
    rw [sndJoin, sndJoin, sndJoin]
    exact ⟨(strip _).1 (p.1.map_comp f g), (strip _).1 (p.2.map_comp f g)⟩

private theorem secHE {C : Context.{u}} {F F' : Family C}
    {s : Section F} {t : Section F'} (e : F = F')
    (a : ∀ x, s.obj x ≍ t.obj x)
    (b : ∀ {x y : C} (f : x ⟶ y), s.map f ≍ t.map f) : s ≍ t := by
  subst F'
  cases s with | mk o m i c =>
    cases t with | mk p n j d =>
      have q : o = p := funext fun x => eq_of_heq (a x)
      subst p
      have r : @m = @n := by funext x y f; exact eq_of_heq (b f)
      subst n
      rfl

def equiv : Pairs A B ≃ Section (S A B) where
  toFun := pack A B
  invFun := unpack A B
  left_inv p := by
    refine Sigma.ext ?_ ?_
    · rfl
    exact secHE rfl (fun _ => HEq.rfl) (fun f => heq_of_eq (sndJoin A B p f))
  right_inv s := by
    apply eq_of_heq
    refine secHE rfl (fun _ => HEq.rfl) ?_
    intro x y f
    refine homHE rfl HEq.rfl HEq.rfl HEq.rfl ?_
    exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)

theorem vertPull (r : H ⥤ G) (x : H) :
    vert (reindex A r) (pull A B r) x = vert A B (r.obj x) := by
  have e : ι (cats (reindex A r)) x ⋙ lift A r = ι (cats A) (r.obj x) := by
    refine Functor.hext (fun _ => rfl) ?_
    intro a b h
    apply homHE rfl HEq.rfl HEq.rfl (heq_of_eq (r.map_id x))
    exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _).symm
  exact congrArg (fun i => i ⋙ B) e

private theorem pushHE {C D : Type u} [Category.{u} C] [Category.{u} D]
    {V V' : C ⥤ Cat.{u,u}} {W W' : D ⥤ Cat.{u,u}} {F : C ⥤ D}
    (α : V ⟶ F ⋙ W) (β : V' ⟶ F ⋙ W') (v : V = V') (w : W = W')
    (h : ∀ x, α.app x ≍ β.app x) :
    Grothendieck.map α ⋙ pre W F ≍ Grothendieck.map β ⋙ pre W' F := by
  subst V' W'
  exact heq_of_eq (pushEq α β rfl h)

theorem stable (r : H ⥤ G) :
    S (reindex A r) (pull A B r) = reindex (S A B) r := by
  refine Functor.hext (fun x => congrArg extend (vertPull A B r x)) ?_
  intro x y f
  exact pushHE (horizontal (reindex A r) (pull A B r) f) (horizontal A B (r.map f))
    (congrArg cats (vertPull A B r x)) (congrArg cats (vertPull A B r y)) (fun _ => HEq.rfl)

private theorem objHE {C : Type u} [Category.{u} C] {F F' : C ⥤ Cat.{u,u}}
    {X : Grothendieck F} {X' : Grothendieck F'}
    (e : F = F') (a : X.base = X'.base) (b : X.fiber ≍ X'.fiber) : X ≍ X' := by
  subst F'
  cases X with | mk i j =>
    cases X' with | mk k l =>
      change i = k at a
      subst k
      change j ≍ l at b
      cases b
      rfl

theorem packStable (r : H ⥤ G) (p : Pairs A B) :
    pack (reindex A r) (pull A B r) ⟨restrict p.1 r, restrict p.2 r⟩ ≍
      restrict (pack A B p) r := by
  refine secHE (stable A B r) (fun x =>
    objHE (congrArg cats (vertPull A B r x)) rfl HEq.rfl) ?_
  intro x y f
  have e := congrArg cats (vertPull A B r y)
  refine homHE e (objHE e rfl HEq.rfl) (objHE e rfl HEq.rfl) HEq.rfl ?_
  exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _).symm

/-- Both projections commute with substitution, with the section transported
along the strict equality of sum families. -/
theorem unpackStable (r : H ⥤ G) (s : Section (S A B))
    (t : Section (S (reindex A r) (pull A B r))) (h : t ≍ restrict s r) :
    unpack (reindex A r) (pull A B r) t =
      ⟨restrict (unpack A B s).1 r, restrict (unpack A B s).2 r⟩ := by
  let E := equiv (reindex A r) (pull A B r)
  apply E.injective
  change E (E.symm t) = _
  rw [E.apply_symm_apply]
  have q := packStable A B r (unpack A B s)
  have e : pack A B (unpack A B s) = s := (equiv A B).apply_symm_apply s
  rw [e] at q
  exact eq_of_heq (h.trans q.symm)

theorem construction : Expected.construction.{u} := by
  refine ⟨@laws, @equiv, ?_⟩
  intro G A B
  refine ⟨?_, (equiv A B).apply_symm_apply, fun r => ⟨stable A B r, packStable A B r⟩⟩
  intro p
  refine ⟨⟨fun _ => rfl, ?_⟩, (equiv A B).symm_apply_apply p⟩
  intro x y f
  exact ⟨HEq.rfl, eqToHom_comp_heq _ _⟩

end
end PC2D1.FND04.GSums
