import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GSums
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GProducts
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GIdentity
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SmallFamily

open CategoryTheory
universe u
namespace PC2D1.FND04.GCodes
open GContext
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {κ : Cardinal.{u}} {G H : Context.{u+1}} {A : Family G}

def asTerm (X : Codes κ G) : Section (universeFamily κ G) where
  obj := X.obj
  map f := X.map f
  map_id x := X.map_id x
  map_comp f g := (X.map_comp f g).trans (Category.id_comp _).symm

def fromTerm (s : Section (universeFamily κ G)) : Codes κ G where
  obj := s.obj
  map f := s.map f
  map_id x := s.map_id x
  map_comp f g := (s.map_comp f g).trans (Category.id_comp _)

theorem universeTerms : Expected.universeTerms.{u} := by
  intro κ G
  exact ⟨⟨asTerm,fromTerm,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ _ _ => HEq.rfl⟩

namespace Label
variable {C : Context.{u+1}} (l : Label κ C)

def setCode : Code κ where
  set := ZFSet.sep (fun z => ∃ a, l.name a = z) l.small.choose
  small := ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset l.small.choose_spec.1

def put (a : C) : ↥l.setCode.set :=
  ⟨l.name a, (ZFSet.mem_sep (p := fun z => ∃ a, l.name a = z) (x := l.small.choose)).mpr ⟨l.small.choose_spec.2 a,a,rfl⟩⟩

def equiv : C ≃ ↥l.setCode.set :=
  Equiv.ofBijective l.put ⟨fun _ _ e => l.inj (congrArg Subtype.val e), by
    intro z
    obtain ⟨a,ha⟩ := ((ZFSet.mem_sep (p := fun z => ∃ a, l.name a = z) (x := l.small.choose)).mp z.property).2
    exact ⟨a,Subtype.ext ha⟩⟩

def disc : C ≃ Discrete ↥l.setCode.set :=
  l.equiv.trans ⟨Discrete.mk,Discrete.as,fun _ => rfl,fun _ => rfl⟩

def forward : C ⥤ Discrete ↥l.setCode.set where
  obj := l.disc
  map f := eqToHom (congrArg l.disc (l.eq f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def iso : C ≅ (decode κ).obj l.setCode where
  hom := l.forward
  inv := Discrete.functor l.equiv.symm
  hom_inv_id := by
    refine CategoryTheory.Functor.ext (fun x => l.equiv.symm_apply_apply x) ?_
    intro x y f
    exact @Subsingleton.elim _ (l.thin _ _) _ _
  inv_hom_id := Discrete.functor_ext fun a => congrArg Discrete.mk (l.equiv.apply_symm_apply a)
end Label

def transport (A : Family G) {x y : G} (f : x ⟶ y) :
    (cats A).obj x ≃ (cats A).obj y where
  toFun := (GProducts.act A f).obj
  invFun := (GProducts.act A (inv f)).obj
  left_inv a := Functor.congr_obj (congrArg Cat.Hom.toFunctor
    (show (cats A).map f ≫ (cats A).map (inv f) = 𝟙 _ by simp)) a
  right_inv a := Functor.congr_obj (congrArg Cat.Hom.toFunctor
    (show (cats A).map (inv f) ≫ (cats A).map f = 𝟙 _ by simp)) a

variable (L : Labels κ A)

def codes : Codes κ G where
  obj x := (L x).setCode
  map {x y} f := (L x).equiv.symm.trans ((transport A f).trans (L y).equiv)
  map_id x := by
    apply Equiv.ext
    intro a
    change (L x).equiv ((GProducts.act A (𝟙 x)).obj ((L x).equiv.symm a)) = a
    simp [GProducts.act]
  map_comp {x y z} f g := by
    apply Equiv.ext
    intro a
    change (L z).equiv ((GProducts.act A (f ≫ g)).obj ((L x).equiv.symm a)) =
      (L z).equiv ((GProducts.act A g).obj ((L y).equiv.symm
        ((L y).equiv ((GProducts.act A f).obj ((L x).equiv.symm a)))))
    simp [GProducts.act]

theorem conjugate {x y : G} (f : x ⟶ y) (a : A.obj x) :
    (GProducts.act (El (codes L)) f).obj ((L x).disc a) =
      (L y).disc ((GProducts.act A f).obj a) := by
  change Discrete.mk ((L y).equiv ((GProducts.act A f).obj
    ((L x).equiv.symm ((L x).equiv a)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def relabel : A ≅ El (codes L) :=
  NatIso.ofComponents (fun x => (L x).iso) (by
    intro x y f
    refine CategoryTheory.Functor.ext (fun a => (conjugate L f a).symm) ?_
    intro a b h
    exact @Subsingleton.elim _ ((inferInstance : Quiver.IsThin
      (Discrete ↥(L y).setCode.set)) _ _) _ _)

def encode : GProducts.Change A (El (codes L)) := ⟨𝟭 _,(relabel L).hom⟩
def restore : GProducts.Change (El (codes L)) A := ⟨𝟭 _,(relabel L).inv⟩

def termEquiv : Section A ≃ Section (El (codes L)) where
  toFun := (encode L).push
  invFun := (restore L).push
  left_inv s := by
    refine GProducts.sec_ext (fun x => (L x).equiv.symm_apply_apply (s.obj x)) ?_
    intro x y f
    exact @Subsingleton.elim _ ((L y).thin _ _) _ _
  right_inv s := by
    refine GProducts.sec_ext (fun x => (L x).disc.apply_symm_apply (s.obj x)) ?_
    intro x y f
    exact @Subsingleton.elim _ ((inferInstance : Quiver.IsThin
      (Discrete ↥(L y).setCode.set)) _ _) _ _

def normal : Normal L where
  code := codes L
  obj x := (L x).disc
  names _ _ := rfl
  action := conjugate L
  iso := relabel L
  iso_obj _ _ := rfl
  terms := termEquiv L
  term_obj _ _ := rfl

theorem normal_restrict (r : H ⥤ G) (s : Section A) :
    (normal (pullLabel L r)).terms (restrict s r) ≍ restrict ((normal L).terms s) r := by
  apply heq_of_eq
  refine GProducts.sec_ext (fun _ => rfl) ?_
  intro x y f
  exact @Subsingleton.elim _ ((inferInstance : Quiver.IsThin
    (Discrete ↥(L (r.obj y)).setCode.set)) _ _) _ _

theorem code_restrict (r : H ⥤ G) : (normal (pullLabel L r)).code = r ⋙ (normal L).code := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y f
  apply heq_of_eq
  exact Equiv.ext fun _ => rfl

theorem normalize : Expected.normalize.{u} := by
  refine ⟨fun L => normal L, ?_⟩
  intro κ G H A L r
  refine ⟨code_restrict L r,rfl,normal_restrict L r,(normal L).terms.symm_apply_apply,
    (normal L).terms.apply_symm_apply,?_,?_⟩
  · intro T e
    constructor <;> intro <;> simp
  · intro B M h k
    subst B
    cases eq_of_heq k
    refine ⟨code_restrict L r,rfl,?_⟩
    intro s t e
    rw [eq_of_heq e]
    exact normal_restrict L r s

variable (h : κ.IsInaccessible)

def idLabel (h : κ.IsInaccessible) (X : Codes κ G) (a b : Section (El X)) (x : G) :
    Label κ ((GIdentity.identity a b).obj x) where
  name _ := ∅
  inj := by
    intro p q _
    apply Discrete.as_bijective.injective
    exact @Subsingleton.elim _ ((inferInstance : Quiver.IsThin
      (Discrete ↥(X.obj x).set)) _ _) _ _
  small := by
    have e := (SmallFamily.closure κ h).2.1
    exact ⟨insert ∅ (∅ : ZFSet), ((SmallFamily.closure κ h).2.2.2 _ e).2.2.2.2 _ e
      |>.1, fun _ => by simp⟩
  eq f := Discrete.as_bijective.injective (Discrete.eq_of_hom f)
  thin := GIdentity.thin a b x

theorem identities : Expected.identities.{u} := by
  intro κ h
  refine ⟨fun X a b => idLabel h X a b, ?_⟩
  intro G H X a b r
  exact ⟨fun _ _ => rfl,rfl,HEq.rfl⟩

abbrev Vertical (X : Code κ) := Codes κ (Grpd.of (Discrete ↥X.set))
variable {X : Code κ} (D : Vertical X)
abbrev sets : SetFamilies.Family X.set := fun a => (D.obj (Discrete.mk a)).set
abbrev Total := Ext (El D)

def sumName (p : Total D) : ZFSet.{u} :=
  ZFSet.pair (show Discrete ↥X.set from p.base).as.val
    (show Discrete ↥(D.obj p.base).set from p.fiber).as.val

theorem total_eq {p q : Total D} (e : p.base = q.base) (d : HEq p.fiber q.fiber) :
    p = q := by
  cases p; cases q
  dsimp at *
  subst_vars
  congr

def sumLabel (h : κ.IsInaccessible) : Label κ (extend (El D)) where
  name := sumName D
  inj := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    obtain ⟨e1,e2⟩ := ZFSet.pair_inj.mp e
    have ij : i = j := Discrete.as_bijective.injective (Subtype.ext e1)
    subst j
    exact total_eq D rfl (heq_of_eq (Discrete.as_bijective.injective (Subtype.ext e2)))
  small := by
    have t := SmallFamily.families κ h X.set X.small (sets D)
      (fun a => (D.obj (Discrete.mk a)).small)
    refine ⟨SetFamilies.extend (sets D), t.2.2.2.1, fun p => ?_⟩
    exact (SetFamilies.tag (sets D) (show Discrete ↥X.set from p.base).as
      (show Discrete ↥(D.obj p.base).set from p.fiber).as).property
  eq := by
    rintro ⟨i,a⟩ ⟨j,b⟩ f
    have ij : i = j := Discrete.as_bijective.injective (Discrete.eq_of_hom f.base)
    subst j
    have ei : f.base = 𝟙 i := Discrete.hom_eq
    have ff := f.fiber
    rw [ei, (cats (El D)).map_id] at ff
    exact total_eq D rfl (heq_of_eq (Discrete.as_bijective.injective (Discrete.eq_of_hom ff)))
  thin := by
    intro p q
    constructor
    intro f g
    apply Grothendieck.ext _ _ (Discrete.hom_eq)
    exact Discrete.hom_eq

def values (s : Section (El D)) : SetFamilies.Term (sets D) :=
  fun a => (show Discrete ↥(D.obj (Discrete.mk a)).set from s.obj (Discrete.mk a)).as

theorem graph_inj {Z : ZFSet.{u}} {B : SetFamilies.Family Z} {s t : SetFamilies.Term B}
    (e : SetFamilies.termGraph s = SetFamilies.termGraph t) (a : Z) : s a = t a := by
  have ha : ZFSet.pair a.val (s a).val ∈ SetFamilies.termGraph t := by
    rw [← e]
    exact ZFSet.mem_range.mpr ⟨a,rfl⟩
  obtain ⟨b,hb⟩ := ZFSet.mem_range.mp ha
  obtain ⟨ba,d⟩ := ZFSet.pair_inj.mp hb
  have : b = a := Subtype.ext ba
  subst b
  exact Subtype.ext d.symm

theorem sec_eq {s t : Section (El D)} (e : ∀ i, s.obj i = t.obj i) : s = t := by
  refine GProducts.sec_ext e ?_
  intro x y f
  exact Discrete.hom_eq

def piLabel (h : κ.IsInaccessible) : Label κ (Grpd.of (Section (El D))) where
  name s := SetFamilies.termGraph (values D s)
  inj := by
    intro s t e
    apply sec_eq D
    intro i
    exact Discrete.as_bijective.injective (graph_inj (s := values D s) (t := values D t)
      e (show Discrete ↥X.set from i).as)
  small := by
    have t := SmallFamily.families κ h X.set X.small (sets D)
      (fun a => (D.obj (Discrete.mk a)).small)
    exact ⟨SmallFamily.functionSet (sets D),t.2.2.2.2.2.2,
      fun s => ZFSet.mem_range.mpr ⟨values D s,rfl⟩⟩
  eq := by
    intro s t m
    exact sec_eq D fun i => Discrete.as_bijective.injective
      (Discrete.eq_of_hom (GProducts.Component.app m i))
  thin := by
    intro s t
    exact ⟨fun _ _ => GProducts.Component.ext fun _ => Discrete.hom_eq⟩

abbrev vertical (X : Codes κ G) (Y : Dep X) (x : G) : Vertical (X.obj x) :=
  GProducts.inc (El X) x ⋙ Y

theorem vertical_sub (X : Codes κ G) (Y : Dep X) (r : H ⥤ G) (x : H) :
    vertical (r ⋙ X) (sub X Y r) x = vertical X Y (r.obj x) :=
  congrArg (fun i => i ⋙ Y) (GProducts.pulledInc_eq r (El X) x)

theorem labels_heq {B : Family G} {M : Labels κ B}
    (e : A = B) (d : ∀ x, L x ≍ M x) : L ≍ M := by
  subst B
  exact heq_of_eq (funext fun x => eq_of_heq (d x))

theorem depCongr {I : Type*} {B : I → Type*} (f : ∀ i, B i) {a b : I} (e : a = b) :
    f a ≍ f b := by subst b; rfl

theorem sums : Expected.sums.{u} := by
  intro κ h
  refine ⟨fun X Y => GSums.laws (El X) (El Y),
    fun X Y x => sumLabel (vertical X Y x) h, ?_⟩
  intro G H X Y r
  have e := GSums.stable (El X) (El Y) r
  refine ⟨fun _ _ => rfl,e,labels_heq _ e ?_⟩
  intro x
  exact depCongr (fun D : Vertical (X.obj (r.obj x)) => sumLabel D h) (vertical_sub X Y r x)

theorem products : Expected.products.{u} := by
  intro κ h
  refine ⟨GProducts.strict,fun X Y x => piLabel (vertical X Y x) h, ?_⟩
  intro G H X Y r
  have e := GProducts.product_reindex r (El Y)
  refine ⟨fun _ _ => rfl,e,labels_heq _ e ?_⟩
  intro x
  exact depCongr (fun D : Vertical (X.obj (r.obj x)) => piLabel D h) (vertical_sub X Y r x)


/-- The inverse relabeling commutes with restriction, also when the
reindexed family is presented by a propositionally equal formula. -/
theorem restore_sub (r : H ⥤ G) {B : Family H} (M : Labels κ B)
    (e : B = reindex A r) (d : M ≍ pullLabel L r)
    (s : Section (El (codes L))) (t : Section (El (codes M)))
    (k : t ≍ restrict s r) :
    (termEquiv M).symm t ≍ restrict ((termEquiv L).symm s) r := by
  subst B
  have hm := eq_of_heq d
  subst M
  apply heq_of_eq
  apply (termEquiv _).injective
  rw [Equiv.apply_symm_apply]
  have w := normal_restrict L r ((termEquiv L).symm s)
  change termEquiv (pullLabel L r) _ ≍ restrict (termEquiv L _) r at w
  rw [Equiv.apply_symm_apply] at w
  exact eq_of_heq (k.trans w.symm)

theorem normalizeAux (r : H ⥤ G) {B : Family H} (M : Labels κ B)
    (e : B = reindex A r) (d : M ≍ pullLabel L r)
    (s : Section A) (t : Section B) (k : t ≍ restrict s r) :
    termEquiv M t ≍ restrict (termEquiv L s) r := by
  subst B
  rw [eq_of_heq d, eq_of_heq k]
  exact normal_restrict L r s

section Operations
variable (h : κ.IsInaccessible) (X : Codes κ G) (Y : Dep X)

abbrev sigmaLabels : Labels κ (GSums.S (El X) (El Y)) :=
  fun x => sumLabel (vertical X Y x) h
abbrev productLabels : Labels κ (rawPi X Y GProducts.strict) :=
  fun x => piLabel (vertical X Y x) h

def pairing := (GSums.equiv (El X) (El Y)).trans (termEquiv (sigmaLabels h X Y))
def abstraction := (GProducts.abstraction.curry (El Y)).trans (termEquiv (productLabels h X Y))

theorem pairing_sub (r : H ⥤ G) (p : GSums.Pairs (El X) (El Y)) :
    pairing h (r ⋙ X) (sub X Y r) ⟨restrict p.1 r,restrict p.2 r⟩ ≍
      restrict (pairing h X Y p) r := by
  have d : sigmaLabels h (r ⋙ X) (sub X Y r) ≍ pullLabel (sigmaLabels h X Y) r :=
    labels_heq _ (GSums.stable (El X) (El Y) r) fun x =>
      depCongr (fun D : Vertical (X.obj (r.obj x)) => sumLabel D h) (vertical_sub X Y r x)
  exact ((normalizeAux (sigmaLabels h X Y) r _ (GSums.stable (El X) (El Y) r) d)
    _ _ (GSums.packStable (El X) (El Y) r p))

theorem abstraction_sub (r : H ⥤ G) (w : Section (El Y)) :
    abstraction h (r ⋙ X) (sub X Y r) (restrict w (GProducts.Along (El X) r)) ≍
      restrict (abstraction h X Y w) r := by
  have d : productLabels h (r ⋙ X) (sub X Y r) ≍ pullLabel (productLabels h X Y) r :=
    labels_heq _ (GProducts.product_reindex r (El Y)) fun x =>
      depCongr (fun D : Vertical (X.obj (r.obj x)) => piLabel D h) (vertical_sub X Y r x)
  exact normalizeAux (productLabels h X Y) r _ (GProducts.product_reindex r (El Y)) d
    _ _ (GProducts.abstract_reindex r w)

theorem application_beta (w : Section (El Y)) (a : Section (El X)) :
    restrict ((abstraction h X Y).symm (abstraction h X Y w)) (GProducts.argument a) =
      restrict w (GProducts.argument a) := by rw [Equiv.symm_apply_apply]

open GIdentity in
theorem based_beta (a : Section (El X)) (D : Family (Based a))
    (d : Section (reindex D (incl a))) :
    J a D d a ((termEquiv (idLabel h X a a)).symm
      (termEquiv (idLabel h X a a) (reflTerm a))) = d := by
  rw [Equiv.symm_apply_apply]
  exact computation a D d
end Operations
end
end PC2D1.FND04.GCodes
