import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GContext

open CategoryTheory PC2D1.FND04.GContext
universe u
namespace PC2D1.FND04.GIdentity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {G H : Context.{u}} {A : Family G}

abbrev Path (a b : Section A) (x : G) := a.obj x ⟶ b.obj x

def act (a b : Section A) {x y : G} (f : x ⟶ y) (p : Path a b x) : Path a b y :=
  inv (C := (A.obj y : Type u)) (a.map f) ≫ ((cats A).map f).toFunctor.map p ≫ b.map f

attribute [local simp] eqToHom_map

theorem square (a b : Section A) {x y : G} (f : x ⟶ y) (p : Path a b x) (q : Path a b y) :
    act a b f p = q ↔ ((cats A).map f).toFunctor.map p ≫ b.map f = a.map f ≫ q := by
  unfold act
  exact IsIso.inv_comp_eq (C := (A.obj y : Type u)) (a.map f)

theorem act_id (a b : Section A) (x : G) (p : Path a b x) : act a b (𝟙 x) p = p := by
  rw [square, a.map_id, b.map_id]
  rw [Functor.congr_hom congr($((cats A).map_id x).toFunctor) p]
  simp

theorem act_comp (a b : Section A) {x y z : G} (f : x ⟶ y) (g : y ⟶ z) (p : Path a b x) :
    act a b (f ≫ g) p = act a b g (act a b f p) := by
  rw [square, a.map_comp, b.map_comp, ← Category.assoc,
    Functor.congr_hom congr($((cats A).map_comp f g).toFunctor) p]
  have e := (square a b f p _).mp rfl
  have d := (square a b g (act a b f p) _).mp rfl
  simp only [Cat.Hom.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, e]
  simp only [Functor.map_comp, Category.assoc, d]

def identity (a b : Section A) : Family G where
  obj x := Grpd.of (Discrete (Path a b x))
  map f := Discrete.functor fun p => Discrete.mk (act a b f p)
  map_id x := Discrete.functor_ext fun p => congrArg Discrete.mk (act_id a b x p)
  map_comp f g := Discrete.functor_ext fun p => congrArg Discrete.mk (act_comp a b f g p)

theorem thin (a b : Section A) (x : G) : Quiver.IsThin ((cats (identity a b)).obj x) :=
  show Quiver.IsThin (Discrete (Path a b x)) from fun _ _ => inferInstance

def reflTerm (a : Section A) : Section (identity a a) where
  obj x := Discrete.mk (𝟙 (a.obj x))
  map f := ⟨(square a a f _ _).mpr (by simp)⟩
  map_id _ := @Subsingleton.elim _ (thin a a _ _ _) _ _
  map_comp _ _ := @Subsingleton.elim _ (thin a a _ _ _) _ _

abbrev variableTerm (A : Family G) : Section (reindex A (G := G) (H := extend A) (proj A)) :=
  (split (H := extend A) A (𝟭 _)).2

abbrev paths (a : Section A) : Family (extend A) :=
  identity (restrict a (H := extend A) (proj A)) (variableTerm A)

abbrev Based (a : Section A) := extend (paths a)

abbrev graph (a : Section A) : G ⥤ extend A := pair A ⟨𝟭 G, a⟩

abbrev incl (a : Section A) : G ⥤ Based a := pair (paths a) ⟨graph a, reflTerm a⟩

abbrev forgetPath (a : Section A) : Based a ⥤ G := proj (paths a) ⋙ proj A

abbrev endpoint (a : Section A) (z : Based a) : a.obj z.base.base ⟶ z.base.fiber := z.fiber.as

def step (a : Section A) (z : Based a) : (incl a).obj z.base.base ⟶ z where
  base := (Grothendieck.ι (cats A) z.base.base).map (endpoint a z)
  fiber := by
    refine ⟨(square (restrict a (H := extend A) (proj A)) (variableTerm A) _ _ _).mpr ?_⟩
    change ((cats A).map (𝟙 z.base.base)).toFunctor.map (𝟙 _) ≫
      (eqToHom (by simp) ≫ endpoint a z) = a.map (𝟙 _) ≫ endpoint a z
    simp [a.map_id]

theorem pathExt (a : Section A) {x y : Based a} {f g : x ⟶ y} (h : f.base = g.base) :
    f = g := by
  apply Grothendieck.ext _ _ h
  exact @Subsingleton.elim _ (thin _ _ _ _ _) _ _

theorem commutes (a : Section A) {x y : Based a} (w : x ⟶ y) :
    ((cats A).map w.base.base).toFunctor.map (endpoint a x) ≫ w.base.fiber =
      a.map w.base.base ≫ endpoint a y :=
  (square (restrict a (H := extend A) (proj A)) (variableTerm A) w.base _ _).mp w.fiber.1

def comparison (a : Section A) : forgetPath a ⋙ incl a ⟶ 𝟭 (Based a) where
  app := step a
  naturality x y w := by
    apply pathExt a
    change CategoryStruct.comp (obj := Ext A) ((graph a).map w.base.base) (step a y).base =
      CategoryStruct.comp (obj := Ext A) (step a x).base w.base
    apply Grothendieck.ext _ _ (show w.base.base ≫ 𝟙 _ = 𝟙 _ ≫ w.base.base by simp)
    dsimp only [Grothendieck.comp_fiber, graph, pair, Functor.id_map, step, Grothendieck.ι]
    simp only [Functor.congr_hom congr($((cats A).map_id y.base.base).toFunctor) (a.map w.base.base),
      eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Cat.Hom.id_map, CategoryTheory.Functor.map_comp, commutes a w]

def push {B C : Family G} (τ : cats B ⟶ cats C) (d : Section B) : Section C :=
  (split (H := G) C (graph d ⋙ Grothendieck.map τ)).2

def elim (a : Section A) (D : Family (Based a)) (d : Section (reindex D (incl a))) : Section D :=
  push (B := reindex D (forgetPath a ⋙ incl a)) (C := D)
    (Functor.whiskerRight (comparison a) (cats D)) (restrict d (forgetPath a))

abbrev baseLift (a : Section A) (s : H ⥤ G) : Based (restrict a s) ⥤ Based a :=
  lift (paths a) (H := extend (reindex A s)) (lift A s)

abbrev atPath (a b : Section A) (p : Section (identity a b)) : G ⥤ Based a :=
  pair (paths a) ⟨graph b, p⟩

def J (a : Section A) (D : Family (Based a)) (d : Section (reindex D (incl a)))
    (b : Section A) (p : Section (identity a b)) : Section (reindex D (atPath a b p)) :=
  restrict (elim a D d) (atPath a b p)

namespace Expected

def action : Prop := ∀ {G : Context.{u}} {A : Family G} (a b : Section A),
  (∀ (x : G) (p : Path a b x), act a b (𝟙 x) p = p) ∧
  ∀ {x y z : G} (f : x ⟶ y) (g : y ⟶ z) (p : Path a b x),
    act a b (f ≫ g) p = act a b g (act a b f p)

def natural : Prop := ∀ {G : Context.{u}} {A : Family G} (a : Section A),
  incl a ⋙ forgetPath a = 𝟭 G ∧
  (∀ x : G, step a ((incl a).obj x) = 𝟙 ((incl a).obj x)) ∧
  ∀ {x y : Based a} (w : x ⟶ y),
    (incl a).map ((forgetPath a).map w) ≫ step a y = step a x ≫ w

def transport : Prop := ∀ {G : Context.{u}} {A : Family G} (a : Section A)
    (D : Family (Based a)) (d : Section (reindex D (incl a))),
    (∀ z : Based a, (elim a D d).obj z =
      ((cats D).map (step a z)).toFunctor.obj (d.obj z.base.base)) ∧
    ∀ {x y : Based a} (w : x ⟶ y),
      (elim a D d).map w =
        (eqToHom ((Functor.whiskerRight (comparison a) (cats D)).naturality w).symm).toNatTrans.app
          (d.obj x.base.base) ≫ ((cats D).map (step a y)).toFunctor.map (d.map w.base.base)

def computation : Prop := ∀ {G : Context.{u}} {A : Family G} (a : Section A)
    (D : Family (Based a)) (d : Section (reindex D (incl a))),
    J a D d a (reflTerm a) = d

def substitution : Prop := ∀ {G H : Context.{u}} {A : Family G} (s : H ⥤ G) (a b : Section A),
  reindex (identity a b) s = identity (restrict a s) (restrict b s) ∧
  restrict (reflTerm a) s = reflTerm (restrict a s) ∧
  incl (restrict a s) ⋙ baseLift a s = s ⋙ incl a ∧
  (∀ z : Based (restrict a s), (baseLift a s).map (step (restrict a s) z) =
    step a ((baseLift a s).obj z)) ∧
  ∀ (D : Family (Based a)) (d : Section (reindex D (incl a))),
    restrict (elim a D d) (baseLift a s) =
      elim (restrict a s) (reindex D (baseLift a s)) (restrict d s) ∧
    ∀ p : Section (identity a b), restrict (J a D d b p) s =
      J (restrict a s) (reindex D (baseLift a s)) (restrict d s) (restrict b s) (restrict p s)

end Expected
end
end PC2D1.FND04.GIdentity
