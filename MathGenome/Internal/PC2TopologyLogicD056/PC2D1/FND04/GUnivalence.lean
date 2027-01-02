import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GUnivalence

open CategoryTheory
universe u
namespace PC2D1.FND04.GUnivalence
open GContext GCodes GProducts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (A T : D.{u})

theorem sumExt (B : A.C → D.{u}) (h : ∀ x, Subsingleton (B x).C)
    {s t : (sumD A B).C} (e : s.base = t.base) : s = t := by
  obtain ⟨x,a⟩ := s
  obtain ⟨y,b⟩ := t
  change x = y at e
  subst y
  cases @Subsingleton.elim _ (h x) a b
  rfl

theorem piSub (B : A.C → D.{u}) (h : ∀ x, Subsingleton (B x).C) :
    Subsingleton (piD A B).C :=
  ⟨fun _ _ => secExt A B fun x => @Subsingleton.elim _ (h x) _ _⟩

def join (x y : A.C) (h : x = y) : (paths A x y).C := Discrete.mk (eqToHom h)

theorem single (c : (contr A).C) (z : A.C) : c.base = z :=
  A.sep (show Discrete (c.base ⟶ z) from
    (show Section (fam A (fun y => paths A c.base y)) from c.fiber).obj z).as

theorem contrSub : Subsingleton (contr A).C := by
  refine ⟨fun s t => sumExt A _ ?_ (single A s t.base)⟩
  intro x
  apply piSub
  intro y
  constructor
  intro p q
  exact Discrete.ext (@Subsingleton.elim _ (A.thin x y) _ _)

def contract (x : A.C) (h : ∀ z : A.C, x = z) : (contr A).C :=
  ⟨x, sec A (fun y => paths A x y) fun z => join A x z (h z)⟩

variable (f : A.C → T.C)
theorem iseSub : Subsingleton (ise A T f).C := piSub T _ fun _ => contrSub _

theorem bijective (c : (ise A T f).C) : Function.Bijective f := by
  let d := fun y => (show Section (fam T fun z => contr (fiber A T f z)) from c).obj y
  constructor
  · intro x y e
    let u : (fiber A T f (f y)).C := ⟨x, join T _ _ e⟩
    let v : (fiber A T f (f y)).C := ⟨y, join T _ _ rfl⟩
    exact congrArg (fun z : (fiber A T f (f y)).C => z.base)
      ((single _ (d (f y)) u).symm.trans (single _ (d (f y)) v))
  · intro y
    let z : (fiber A T f y).C := (show (contr (fiber A T f y)).C from d y).base
    exact ⟨z.base, T.sep (show Discrete (f z.base ⟶ y) from z.fiber).as⟩

def certify (h : Function.Bijective f) : (ise A T f).C :=
  sec T (fun y => contr (fiber A T f y)) fun y =>
    contract (fiber A T f y) ⟨(h.2 y).choose, join T _ _ (h.2 y).choose_spec⟩ fun z => by
      apply sumExt
      · intro x
        exact ⟨fun _ _ => Discrete.ext (@Subsingleton.elim _ (T.thin (f x) y) _ _)⟩
      exact h.1 ((h.2 y).choose_spec.trans
        (T.sep (show Discrete (f z.base ⟶ y) from z.fiber).as).symm)

def pack (p : A.C ≃ T.C) : (eqvs A T).C :=
  ⟨sec A (fun _ => T) p, certify A T p p.bijective⟩

def classify : (A.C ≃ T.C) ≃ (eqvs A T).C where
  toFun := pack A T
  invFun e := Equiv.ofBijective (underlying A T e) (bijective A T _ e.fiber)
  left_inv _ := Equiv.ext fun _ => rfl
  right_inv _ := sumExt _ _ (fun _ => iseSub _ _ _) (secExt _ _ fun _ => rfl)

variable {κ : Cardinal.{u}}
def unbox (X : Code κ) : (decoded X).C ≃ ↥X.set :=
  ⟨Discrete.as, Discrete.mk, fun _ => rfl, fun _ => rfl⟩

def classifier : Classifier κ := fun X Y =>
  (Equiv.equivCongr (unbox X).symm (unbox Y).symm).trans
    (classify (decoded X) (decoded Y))

theorem classification : Expected.classification.{u} := by
  intro κ
  exact ⟨classifier, fun _ _ _ _ => rfl, fun X Y => ⟨(E X Y).thin, fun _ _ => (E X Y).sep⟩⟩

def send (f : A.C → T.C) : A.C ⥤ T.C where
  obj := f
  map g := eqToHom (congrArg f (A.sep g))
  map_id _ := @Subsingleton.elim _ (T.thin _ _) _ _
  map_comp _ _ := @Subsingleton.elim _ (T.thin _ _) _ _

theorem funExt {s t : A.C ⥤ T.C} (h : ∀ x, s.obj x = t.obj x) : s = t :=
  CategoryTheory.Functor.ext h fun _ _ _ => @Subsingleton.elim _ (T.thin _ _) _ _

theorem transport : Expected.transport.{u} := by
  intro κ G a z x
  change Discrete.mk ((show ↥(show Code κ from a.obj z.base.base).set ≃
    ↥((ends a).obj z).set from (GIdentity.step a z).base.fiber) x) = _
  unfold GIdentity.step
  dsimp only [Grothendieck.ι]
  rw [eqToHom_refl, Category.id_comp]

variable {G : Context.{u+1}} (q : Classifier κ)
open GIdentity
variable (a b : Section (universeFamily κ G))

def motive : Family G where
  obj x := (E (a.obj x) (b.obj x)).C
  map {x y} w := send (E (a.obj x) (b.obj x)) (E (a.obj y) (b.obj y)) fun e =>
    q _ _ (GIdentity.act a b w ((q _ _).symm e))
  map_id x := by
    apply funExt (E (a.obj x) (b.obj x)) (E (a.obj x) (b.obj x))
    intro e
    change q _ _ (GIdentity.act a b (𝟙 x) ((q _ _).symm e)) = e
    rw [act_id, Equiv.apply_symm_apply]
  map_comp {x y z} f g := by
    apply funExt (E (a.obj x) (b.obj x)) (E (a.obj z) (b.obj z))
    intro e
    change q _ _ (GIdentity.act a b (f ≫ g) ((q _ _).symm e)) =
      q _ _ (GIdentity.act a b g ((q _ _).symm (q _ _ (GIdentity.act a b f ((q _ _).symm e)))))
    rw [act_comp, Equiv.symm_apply_apply]

theorem move {x y : G} (w : x ⟶ y) (p : Path a b x) :
    (GProducts.act (motive q a b) w).obj (q _ _ p) = q _ _ (GIdentity.act a b w p) := by
  change q _ _ (GIdentity.act a b w ((q _ _).symm (q _ _ p))) = _
  rw [Equiv.symm_apply_apply]

def unitSection : Section (motive q a a) where
  obj x := q _ _ (𝟙 (a.obj x))
  map f := eqToHom ((move q a a f _).trans
    (congrArg (q _ _) ((square a a f _ _).mpr (by simp))))
  map_id x := @Subsingleton.elim _ ((E (a.obj x) (a.obj x)).thin _ _) _ _
  map_comp {_ _ z} _ _ := @Subsingleton.elim _ ((E (a.obj z) (a.obj z)).thin _ _) _ _

theorem induction : Expected.induction.{u} := by
  intro κ q _ G a
  let l := restrict a (H := Based a) (forgetPath a)
  let r := restrict (variableTerm (universeFamily κ G)) (H := Based a) (proj (GIdentity.paths a))
  have stepEq (z : Based a) (p : a.obj z.base.base ⟶ a.obj z.base.base) :
      GIdentity.act l r (step a z) p = p ≫ endpoint a z := by
    apply (square l r _ _ _).mpr
    change p ≫ (eqToHom _ ≫ endpoint a z) = a.map (𝟙 _) ≫ p ≫ endpoint a z
    rw [a.map_id, eqToHom_refl, Category.id_comp]
    exact (Category.id_comp (p ≫ endpoint a z)).symm
  refine ⟨motive q l r, fun _ => rfl, fun w p => move q l r w p, ?_, unitSection q a, fun _ => rfl, ?_⟩
  · intro z p
    exact (move q l r (step a z) p).trans (congrArg (q _ _) (stepEq z p))
  · intro z
    exact (move q l r (step a z) (𝟙 (a.obj z.base.base))).trans
      (congrArg (q _ _) ((stepEq z _).trans (Category.id_comp _)))

def singleFamily {H : Context.{u}} (V : H → D.{u}) (c : ∀ x, (V x).C)
    (h : ∀ x, Subsingleton (V x).C) : Family H where
  obj x := (V x).C
  map {x y} _ := send (V x) (V y) fun _ => c y
  map_id x := funExt (V x) (V x) fun _ => @Subsingleton.elim _ (h x) _ _
  map_comp {x _ z} _ _ := funExt (V x) (V z) fun _ => @Subsingleton.elim _ (h z) _ _

theorem uniqueSection {H : Context.{u}} (W : Family H)
    (c : ∀ x, Nonempty (W.obj x)) (h : ∀ x, Subsingleton (W.obj x))
    (t : ∀ x, Quiver.IsThin (W.obj x)) : Nonempty (Unique (Section W)) := by
  let s : Section W := {
    obj := fun x => Classical.choice (c x)
    map := fun {_ y} _ => eqToHom (@Subsingleton.elim _ (h y) _ _)
    map_id := fun x => @Subsingleton.elim _ (t x _ _) _ _
    map_comp := fun {_ _ z} _ _ => @Subsingleton.elim _ (t z _ _) _ _ }
  refine ⟨⟨⟨s⟩, ?_⟩⟩
  suffices ∀ v w : Section W, v = w from fun v => this v s
  rintro ⟨v,f,_,_⟩ ⟨w,g,_,_⟩
  have e : v = w := funext fun x => @Subsingleton.elim _ (h x) _ _
  cases e
  congr
  funext x y u
  exact @Subsingleton.elim _ (t y _ _) _ _

def canonical (X Y : Code κ) : (witness q X Y).C :=
  certify _ _ _ ((show (codePaths X Y).C ≃ (X ⟶ Y) from
    ⟨Discrete.as, Discrete.mk, fun _ => rfl, fun _ => rfl⟩).trans (q X Y)).bijective

theorem univalence : Expected.univalence.{u} := by
  intro κ q _
  constructor
  · intro X Y e
    let B := fun z => contr (fiber (codePaths X Y) (E X Y) (idMap q X Y) z)
    let s : Section (fam (E X Y) B) := canonical q X Y
    exact ⟨⟨⟨s.obj e⟩, fun _ => @Subsingleton.elim _ (contrSub _) _ _⟩⟩
  · intro G X Y
    let V := fun x => witness q (X.obj x) (Y.obj x)
    have h : ∀ x, Subsingleton (V x).C := fun _ => iseSub _ _ _
    let c : ∀ x, (V x).C := fun _ => canonical q _ _
    refine ⟨⟨singleFamily V c h, fun _ => rfl⟩, ?_⟩
    intro W e
    apply uniqueSection
    · intro x
      rw [e x]
      exact ⟨c x⟩
    · intro x
      rw [e x]
      exact h x
    · intro x
      rw [e x]
      exact (V x).thin


/-- At a discrete input the vertical family of either type former is
determined by its object assignment, even if the outer base has loops. -/
theorem verticalForms {H : Context.{u}} (U : Family H) (V : Family (extend U))
    (x : H) (sep : ∀ {s t : U.obj x}, (s ⟶ t) → s = t)
    (thin : Quiver.IsThin (U.obj x)) (B : U.obj x → D.{u})
    (h : ∀ y, V.obj ⟨x,y⟩ = (B y).C)
    (l : GSums.Laws U V) (m : Strict.{u}) :
    (GSums.sum U V l).obj x = (sumD ⟨U.obj x,sep,thin⟩ B).C ∧
    (product m V).obj x = (piD ⟨U.obj x,sep,thin⟩ B).C := by
  have e := uniqueAction ⟨U.obj x,sep,thin⟩ B (Fib V x) h
  exact ⟨congrArg (fun F : Family (U.obj x) => extend F) e,
    congrArg (fun F : Family (U.obj x) => Grpd.of (Section F)) e⟩

theorem J_decode (d : Section (reindex (El (ends a)) (incl a)))
    (p : Section (identity a b)) (x : G) :
    (J a (El (ends a)) d b p).obj x =
      Discrete.mk ((show ↥(show Code κ from a.obj x).set ≃ ↥(show Code κ from b.obj x).set
        from endpoint a ((atPath a b p).obj x))
        (show Discrete ↥(show Code κ from a.obj x).set from d.obj x).as) :=
  transport a ((atPath a b p).obj x) _

/-- Conjugation in the motive agrees with the product action on functions. -/
theorem action_run (hq : Correct q) {x y : G} (w : x ⟶ y)
    (p : Path a b x) (v : ↥(show Code κ from a.obj x).set) :
    run (a.obj y) (b.obj y) ((GProducts.act (motive q a b) w).obj (q _ _ p))
      ((show ↥(show Code κ from a.obj x).set ≃ ↥(show Code κ from a.obj y).set from a.map w) v) =
    (show ↥(show Code κ from b.obj x).set ≃ ↥(show Code κ from b.obj y).set from b.map w)
      (run (a.obj x) (b.obj x) (q _ _ p) v) := by
  rw [move, hq _ _ _ _, hq _ _ _ _]
  have e := (square a b w p _).mp rfl
  exact congrArg (fun f : a.obj x ⟶ b.obj y =>
    (show ↥(show Code κ from a.obj x).set ≃ ↥(show Code κ from b.obj y).set from f) v) e.symm

end
end PC2D1.FND04.GUnivalence
