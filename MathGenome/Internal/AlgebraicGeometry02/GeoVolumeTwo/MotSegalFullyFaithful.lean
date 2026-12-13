import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalFullyFaithful
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalFlagExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalFlagRepresentation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalFlagResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCopowers

/-!
# Full faithfulness of Γ on the coherent nerve

The source endpoint space is computed by the core of the functor category.
We compare this core to the strict transformation space by two explicit
homotopies. For the coherent target we use the flag resolution and its
representation of endpoint panels. Relative extension for this resolution
gives a homotopy to a strict transformation, fixed on the boundary.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
open GeoVolumeTwo.MotCategoriesComparison.Weighted (maps)
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalFullyFaithful
open Mot MotCategoriesComparison MotSegalFlagResolution

namespace Source
open MotMappingCore MotMappingCore.LongHom MotMappingEnriched

/-! A panel with constant endpoints depends only on the simplicial set of
crossing families. We compare the two endpoints C,D in Categories with
the point and the core of Fun(C,D) in Spaces. -/

variable {Z : SSet.{u}} {T U : SSet.{u+1}} {n m l : SimplexCategory}
  {a b c : Index n} {s r t : Flag n m}

structure Model (Z : SSet.{u}) where
  P : SSet.{u} → Prop
  core : Bool
  X : Subtype P
  Y : Subtype P
  units : ∀ (i : Subtype P) (m : SimplexCategory), core = true →
    CoreFamily (snd (stdSimplex.obj m) i.val)
  read : ∀ {m : SimplexCategory}, Z.obj (op m) → Family m X.val Y.val
  good : ∀ {m : SimplexCategory} (z : Z.obj (op m)), core = true → CoreFamily (read z)
  inj : ∀ m, Function.Injective (@read m)
  onto : ∀ {m} (f : Family m X.val Y.val), (core = true → CoreFamily f) → ∃ z, read z = f
  nat : ∀ {m l} (z : Z.obj (op m)) (α : l ⟶ m),
    read (Z.map α.op z) = (stdSimplex.map α ▷ _) ≫ read z

namespace Model
variable (M : Model Z)
abbrev N := coherentNerve M.P M.core
abbrev Cell := CoherentSimplex M.P M.core
def pt (X : Subtype M.P) : Vertex M.N where
  ob _ := X
  act _ _ _ _ _ := snd _ _
  inv _ _ _ _ _ := M.units X _
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl
abbrev E := mappingSpace (M.pt M.X) (M.pt M.Y)
def side : Fin 2 → Subtype M.P
  | 0 => M.X
  | 1 => M.Y

abbrev Cross (i j : Fin 2) (m : SimplexCategory) := i = 0 → j = 1 → Z.obj (op m)

def select (i j : Fin 2) (h : i ≤ j) (f : Cross (Z := Z) i j m) :
    Family m (M.side i).val (M.side j).val :=
  match i,j with
  | 0,0 => snd _ _
  | 0,1 => M.read (f rfl rfl)
  | 1,0 => False.elim (by revert h; decide)
  | 1,1 => snd _ _

lemma cross {i j : Fin 2} (h : i ≤ j) (f : Cross (Z := Z) i j m)
    (e : i = 0) (v : j = 1) : HEq (M.select i j h f) (M.read (f e v)) := by
  subst i j; rfl

lemma same {i j : Fin 2} (h : i ≤ j) (f : Cross (Z := Z) i j m)
    (e : i = j) : HEq (M.select i j h f) (snd (stdSimplex.obj m) (M.side i).val) := by
  subst j; fin_cases i <;> rfl

lemma valid {i j : Fin 2} (h : i ≤ j) (f : Cross (Z := Z) i j m) :
    M.core = true → CoreFamily (M.select i j h f) := by
  fin_cases i <;> fin_cases j
  · exact M.units M.X _
  · exact M.good _
  · contradiction
  · exact M.units M.Y _

lemma vertical {i j : Fin 2} (h : i ≤ j) (f : Cross (Z := Z) i j m)
    (g : Cross (Z := Z) i j l) (α : l ⟶ m)
    (eq : ∀ e v, g e v = Z.map α.op (f e v)) :
    M.select i j h g = (stdSimplex.map α ▷ _) ≫ M.select i j h f := by
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction |
    exact (congrArg M.read (eq rfl rfl)).trans (M.nat _ _)

lemma join {i j k : Fin 2} (h : i ≤ j) (g : j ≤ k) (d : i ≤ k)
    (f : Cross (Z := Z) i j m) (q : Cross (Z := Z) j k m) (w : Cross (Z := Z) i k m)
    (left : ∀ e u v, w e v = f e u) (right : ∀ e u v, w e v = q u v) :
    ∀ x, run (M.select i k d w) x =
      run (M.select j k g q) (run (M.select i j h f) x) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try first | exact fun _ => rfl | contradiction
  · intro x
    exact congrArg (fun z => run (M.read z) x) (right rfl rfl rfl)
  · intro x
    exact congrArg (fun z => run (M.read z) x) (left rfl rfl rfl)

end Model

structure Labels (Z : SSet.{u}) (T : SSet.{u+1}) where
  val : ∀ {n m : SimplexCategory} (p : n ⟶ ⦋1⦌) (_x : T.obj (op n))
    {a b : Index n} {s : Flag n m} (_ : Admissible a b s),
    Model.Cross (Z := Z) (p.toOrderHom a) (p.toOrderHom b) m
  vert : ∀ {n m l : SimplexCategory} (p : n ⟶ ⦋1⦌) (x : T.obj (op n))
    {a b : Index n} {s : Flag n m} (h : Admissible a b s) (α : l ⟶ m)
    (k : Admissible a b (s ∘ α.toOrderHom)) e v, val p x k e v = Z.map α.op (val p x h e v)
  join : ∀ {n m : SimplexCategory} (p : n ⟶ ⦋1⦌) (x : T.obj (op n))
    {a b c : Index n} {s t r : Flag n m} (h : Admissible a b s)
    (g : Admissible b c t) (d : Admissible a c r) (_ : ∀ i, r i = s i ∪ t i),
    (∀ e u v, val p x d e v = val p x h e u) ∧ (∀ e u v, val p x d e v = val p x g u v)
  image : ∀ {n m l : SimplexCategory} (p : n ⟶ ⦋1⦌) (x : T.obj (op n)) (α : l ⟶ n)
    {a b : Index l} {s : Flag l m} (h : Admissible a b s) e v,
    val (α ≫ p) (T.map α.op x) h e v = val p x (admissible_image α h) e v

def standard (Z : SSet.{u}) : Labels Z (up.obj Z) where
  val p x _ _ _ h e _ := Z.map (lastLower p h e).op x.down
  vert p x _ _ _ h α k e v := by
    have eq : lastLower p k e = α ≫ lastLower p h e := by
      ext i : 3
      exact (last_spec p k e i).unique (last_spec p h e _)
    rw [eq,op_comp,Functor.map_comp]; rfl
  join p x _ _ _ _ _ _ h g d w := by
    constructor
    · intro e u v
      rw [(last_union p h g d w e).2 u]
    · intro e u v
      rw [(last_union p h g d w e).1 u]
  image p x α _ _ _ h e v := by
    erw [last_image p α h e,op_comp,Functor.map_comp]
    rfl

namespace Model
variable (M : Model Z) (F : Labels Z T) (p : n ⟶ ⦋1⦌) (x : T.obj (op n))

def cell : M.Cell n where
  ob i := M.side (p.toOrderHom i)
  act _ _ _ _ h := M.select _ _ (ordered p h) (F.val p x h)
  inv _ _ _ _ _ := M.valid _ _
  natural _ _ _ _ h _ α k := M.vertical _ _ _ α (F.vert p x h α k)
  unit i m s h _ := by
    generalize F.val p x h = f
    exact (show ∀ (i : Fin 2) (h : i ≤ i) (f : Cross (Z := Z) i i m),
      ∀ x, run (M.select i i h f) x = x from by intro j; fin_cases j <;> intros <;> rfl) _ _ f
  comp _ _ _ _ _ _ _ h g d w := M.join _ _ _ _ _ _ (F.join p x h g d w).1 (F.join p x h g d w).2

def strip : Δ[1] ⊗ T ⟶ M.N where
  app _ := ↾fun z => M.cell F (stdSimplex.objEquiv z.1) z.2
  naturality := by
    intro k j α
    ext z
    apply CoherentSimplex.ext_act
    · rfl
    apply heq_of_eq
    funext a b m s h
    exact congrArg (M.select _ _ (ordered _ h)) (funext fun e => funext fun v =>
      F.image (stdSimplex.objEquiv z.1) z.2 α.unop h e v)

def realize : T ⟶ M.E :=
  Hom.wrap (M.strip F) (by ext n z; rfl) (by ext n z; rfl)

lemma panel : Hom.panel (M.realize F) = M.strip F := Hom.unwrap _ _ _

end Model

namespace Model
variable (M : Model Z) (f : T ⟶ M.E) (p : n ⟶ ⦋1⦌) (x : T.obj (op n))

def tile : M.Cell n := (Hom.panel f).app _ (stdSimplex.objEquiv.symm p,x)

set_option maxHeartbeats 550000 in
lemma restrict (α : l ⟶ n) :
    M.tile f (α ≫ p) (T.map α.op x) = (M.tile f p x).restrict α :=
  by
    let z : (Δ[1] ⊗ T).obj (op n) := (stdSimplex.objEquiv.symm p,x)
    have h := NatTrans.naturality_apply (Hom.panel f) α.op z
    exact h

lemma end_tile (i : Fin 2) : M.tile f (n.const ⦋1⦌ i) x =
    (M.pt (M.side i)).restrict (n.const ⦋0⦌ 0) := by
  fin_cases i
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.sides f).1 _) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.sides f).2 _) x

lemma obj (i : Index n) : (M.tile f p x).ob i = M.side (p.toOrderHom i) := by
  let α := ⦋0⦌.const n i
  have w := M.restrict f p x α
  rw [show α ≫ p = ⦋0⦌.const ⦋1⦌ (p.toOrderHom i) from rfl,M.end_tile] at w
  exact congrArg (fun z => z.ob 0) w.symm

lemma fixed (A : M.Cell n) (h : Admissible a b s) {α : n ⟶ n} (w : Fixes α s) :
    HEq ((A.restrict α).act a b m s h) (A.act a b m s h) := by
  have aux {i j : Index n} {t : Flag n m} (g : Admissible i j t) (l : i = a) (k : j = b)
      (e : t = s) : HEq (A.act _ _ _ _ g) (A.act _ _ _ _ h) := by subst_vars; rfl
  exact aux (admissible_image α h) (w 0 _ (h.2 0).1) (w 0 _ (h.2 0).2.1) (fix_image w)

lemma inside (h : Admissible a b s) (e : p.toOrderHom a = p.toOrderHom b) :
    HEq ((M.tile f p x).act a b m s h) (snd (stdSimplex.obj m) (M.side (p.toOrderHom a)).val) := by
  obtain ⟨α,w,k⟩ := retractFlag h
  have eq : α ≫ p = n.const ⦋1⦌ (p.toOrderHom a) := by
    ext i : 3
    obtain ⟨t,hx⟩ := k i
    exact le_antisymm ((p.toOrderHom.monotone ((h.2 t).2.2 hx).2).trans_eq e.symm)
      (p.toOrderHom.monotone ((h.2 t).2.2 hx).1)
  have z := M.fixed (M.tile f p x) h w
  rw [← M.restrict,eq,M.end_tile] at z
  exact z.symm

lemma represent {A B : Subtype M.P} (q : Family m A.val B.val)
    (ok : M.core = true → CoreFamily q) (e : A = M.X) (v : B = M.Y) :
    ∃ z, HEq q (M.read (m := m) z) := by
  subst A B
  obtain ⟨z,h⟩ := M.onto q ok
  exact ⟨z,heq_of_eq h.symm⟩

lemma crossing (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    ∃ z, HEq ((M.tile f p x).act _ _ _ _ h) (M.read (m := m) z) :=
  M.represent _ ((M.tile f p x).inv _ _ _ _ h)
    (by rw [M.obj,e]; rfl) (by rw [M.obj,v]; rfl)

def label (h : Admissible a b s) : Cross (Z := Z) (p.toOrderHom a) (p.toOrderHom b) m :=
  fun e v => (M.crossing f p x h e v).choose

lemma label_eq (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    HEq ((M.tile f p x).act _ _ _ _ h) (M.read (M.label f p x h e v)) :=
  (M.crossing f p x h e v).choose_spec

lemma select_label (h : Admissible a b s) :
    HEq ((M.tile f p x).act _ _ _ _ h) (M.select _ _ (ordered p h) (M.label f p x h)) := by
  by_cases eq : p.toOrderHom a = p.toOrderHom b
  · exact (M.inside f p x h eq).trans (M.same _ _ eq).symm
  have l := ordered p h
  obtain ⟨e,v⟩ := (show ∀ i j : Fin 2, i ≤ j → i ≠ j → i = 0 ∧ j = 1 from by decide) _ _ l eq
  exact (M.label_eq f p x h e v).trans (M.cross _ _ e v).symm

lemma act_piece (A : M.Cell n) (h : Admissible a b s) (α : l ⟶ m)
    (y : (A.ob a).val.obj (op l)) :
    (A.act a b m s h).app _ (stdSimplex.objEquiv.symm α,y) =
      run (A.act a b l (s ∘ α.toOrderHom) ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩) y := by
  erw [A.natural _ _ _ _ h _ α]
  unfold run
  change _ = (A.act _ _ _ _ h).app _ (stdSimplex.objEquiv.symm (𝟙 _ ≫ α),y)
  rw [Category.id_comp]

def compose {A B C : SSet.{u}} (g : Family m A B) (k : Family m B C) : Family m A C :=
  CartesianMonoidalCategory.lift (fst _ _) g ≫ k

lemma act_comp (A : M.Cell n) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (w : ∀ i, r i = s i ∪ t i) :
    A.act _ _ _ _ d = compose (A.act _ _ _ _ h) (A.act _ _ _ _ g) := by
  ext k y
  let α := stdSimplex.objEquiv y.1
  change (A.act _ _ _ _ d).app _ (stdSimplex.objEquiv.symm α,y.2) =
    (A.act _ _ _ _ g).app _ (stdSimplex.objEquiv.symm α,
      (A.act _ _ _ _ h).app _ (stdSimplex.objEquiv.symm α,y.2))
  rw [M.act_piece,M.act_piece,M.act_piece]
  exact A.comp _ _ _ _ _ _ _ _ _ _ (fun i => w _) _

lemma compose_left {A B C L : SSet.{u}} (g : Family m A B) (k : Family m B C)
    (e : B = L) (v : C = L) (h : HEq k (snd (stdSimplex.obj m) L)) :
    HEq (compose g k) g := by
  subst B C
  have eq := eq_of_heq h
  subst k
  rfl

lemma compose_right {A B C L : SSet.{u}} (g : Family m A B) (k : Family m B C)
    (e : A = L) (v : B = L) (h : HEq g (snd (stdSimplex.obj m) L)) :
    HEq (compose g k) k := by
  subst A B
  have eq := eq_of_heq h
  subst g
  rfl

lemma act_nat {A B C D : SSet.{u}} {g : Family m A B} {k : Family m C D}
    (e : A = C) (v : B = D) (h : HEq g k) (α : l ⟶ m) :
    HEq ((stdSimplex.map α ▷ _) ≫ g) ((stdSimplex.map α ▷ _) ≫ k) := by
  subst A B
  rw [eq_of_heq h]

def labels : Labels Z T where
  val p x _ _ _ h := M.label f p x h
  vert p x a b s h α k e v := by
    apply M.inj
    rw [M.nat]
    apply eq_of_heq
    refine (M.label_eq f p x k e v).symm.trans ?_
    rw [(M.tile f p x).natural _ _ _ _ h _ α k]
    exact act_nat (show ((M.tile f p x).ob a).val = M.X.val by rw [M.obj,e]; rfl)
      (by rw [M.obj,v]; rfl) (M.label_eq f p x h e v) _
  join p x a b c s t r h g d w := by
    constructor
    · intro e u v
      apply M.inj
      apply eq_of_heq
      refine (M.label_eq f p x d e v).symm.trans (HEq.trans ?_ (M.label_eq f p x h e u))
      rw [M.act_comp _ h g d w]
      exact compose_left (L := (M.side (p.toOrderHom b)).val) _ _ (by rw [M.obj])
        (by rw [M.obj,u,v]) (M.inside f p x g (u.trans v.symm))
    · intro e u v
      apply M.inj
      apply eq_of_heq
      refine (M.label_eq f p x d e v).symm.trans (HEq.trans ?_ (M.label_eq f p x g u v))
      rw [M.act_comp _ h g d w]
      exact compose_right (L := (M.side (p.toOrderHom a)).val) _ _ (by rw [M.obj])
        (by rw [M.obj,e,u]) (M.inside f p x h (e.trans u.symm))
  image p x α a b s h e v := by
    apply M.inj
    apply eq_of_heq
    refine (M.label_eq f _ _ h e v).symm.trans (HEq.trans ?_
      (M.label_eq f p x (admissible_image α h) e v))
    rw [M.restrict]
    rfl

theorem realize_labels : M.realize (M.labels f) = f := by
  apply Hom.ext
  rw [M.panel]
  ext k z
  let p := stdSimplex.objEquiv z.1
  change M.cell (M.labels f) p z.2 = M.tile f p z.2
  have aux (A B : M.Cell k.unop) (e : A.ob = B.ob)
      (h : ∀ i j m s w, HEq (A.act i j m s w) (B.act i j m s w)) : A = B := by
    cases A
    cases B
    dsimp only at e h
    subst_vars
    apply CoherentSimplex.ext_act
    · rfl
    apply heq_of_eq
    funext i j m s w
    exact eq_of_heq (h _ _ _ _ _)
  exact aux _ _ (funext fun i => (M.obj f p z.2 i).symm)
    (fun _ _ _ _ h => (M.select_label f p z.2 h).symm)

theorem labels_realize (F : Labels Z T) : M.labels (M.realize F) = F := by
  have aux (a b : Labels Z T) (h : @Labels.val _ _ a = @Labels.val _ _ b) : a = b := by
    cases a; cases b; dsimp only at h; subst_vars; rfl
  apply aux
  funext n m p x a b s h e v
  apply M.inj
  apply eq_of_heq
  refine (M.label_eq (M.realize F) p x h e v).symm.trans ?_
  rw [tile,M.panel]
  exact M.cross (ordered p h) (F.val p x h) e v

def swap (L : Model Z) : M.E ⟶ L.E := L.realize (M.labels (𝟙 M.E))

theorem swap_apply (L : Model Z) : f ≫ M.swap L = L.realize (M.labels f) := by
  apply Hom.ext
  rw [Hom.panel_pre, swap, L.panel, L.panel]
  have eq (n m : SimplexCategory) (p : n ⟶ ⦋1⦌) (x : T.obj (op n)) {a b : Index n}
      {s : Flag n m} (h : Admissible a b s) :
      M.label (𝟙 M.E) p (f.app _ x) h = M.label f p x h := by
    funext e v
    apply M.inj
    apply eq_of_heq
    refine (M.label_eq (𝟙 M.E) _ _ h e v).symm.trans (HEq.trans ?_
      (M.label_eq f p x h e v))
    have k : M.tile f p x = M.tile (𝟙 M.E) p (f.app _ x) := by
      have w := Hom.panel_pre (𝟙 M.E) f
      rw [Category.comp_id] at w
      rw [tile,w]; rfl
    rw [k]
  ext j z
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext a b m s h
  exact congrArg (L.select _ _ (ordered (stdSimplex.objEquiv z.1) h)) (eq _ _ _ _ _)

def change (L : Model Z) : M.E ≅ L.E where
  hom := M.swap L
  inv := L.swap M
  hom_inv_id := by
    rw [L.swap_apply,swap,L.labels_realize,M.realize_labels]
  inv_hom_id := by
    rw [M.swap_apply,swap,M.labels_realize,L.realize_labels]

def into := M.realize (standard Z)

lemma change_into (L : Model Z) : M.into ≫ (M.change L).hom = L.into := by
  change _ ≫ M.swap L = _
  rw [M.swap_apply,into,M.labels_realize]
  rfl

end Model

open MotCategoriesQuasi

def cat (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] : Model (maps C D) where
  P := SSet.Quasicategory
  core := true
  X := ⟨C,inferInstance⟩
  Y := ⟨D,inferInstance⟩
  units i _ _ _ x := MotMappingCore.Pointwise.goodConstant i.val x
  read := Coherent.read
  good z _ := (coreFamily_iff z.val).mp z.property
  inj _ := Coherent.read_inj
  onto f h := ⟨Coherent.pack f (h rfl),Coherent.read_pack _ _⟩
  nat := Coherent.read_nat

def one : Space.{u} := ⟨𝟙_ SSet, MotMappingCore.Pointwise.unitKan⟩

def unitHom (Z : Space.{u}) : Z.val ≅ Mapping one.val Z.val :=
  unitNatIso.app _

def sp (Z : Space.{u}) : Model Z.val where
  P := SSet.KanComplex
  core := false
  X := one
  Y := Z
  units _ _ h := by contradiction
  read z := family one Z ((unitHom Z).hom.app _ z)
  good _ h := by contradiction
  inj m := by
    intro z w e
    apply (mono_iff_injective ((unitHom Z).hom.app _)).mp (by infer_instance)
    exact SSet.yonedaEquiv.symm.injective
      (uncurry_injective ((cancel_epi (β_ _ _).hom).mp e))
  onto f _ := by
    refine ⟨(unitHom Z).inv.app _ (MotMappingEnriched.Resolution.pack one Z f).down,?_⟩
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,Iso.inv_hom_id]
    exact MotMappingEnriched.Resolution.unpack _
  nat z α := by
    rw [NatTrans.naturality_apply,family_natural]

lemma select_sp (Z : Space.{u}) {i j : Fin 2} (w : i ≤ j)
    (g : Model.Cross (Z := Z.val) i j m) (q : MotMappingEnriched.Cross one Z i j m)
    (eq : ∀ e v, (sp Z).read (g e v) = q e v) :
    HEq ((sp Z).select _ _ w g) (select one Z _ _ w q) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact heq_of_eq (eq rfl rfl)

def pt (Z : Space.{u}) := spaceSimplex Z ⦋0⦌

lemma into_sp (Z : Space.{u}) :
    (sp Z).into = up.map (unitHom Z).hom ≫ MotMappingEnriched.reverse (pt one) (pt Z) := by
  apply Hom.ext
  rw [Model.into,Model.panel]
  change _ = uncurry ((_ ≫ MotMappingEnriched.reverse (pt one) (pt Z)) ≫ forgetEndpoints _ _)
  refine Eq.trans ?_ (MotMappingEnriched.Resolution.map_reverse (pt one) (pt Z) (up.map (unitHom Z).hom)).symm
  ext k z
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext a b m s h
  let p := stdSimplex.objEquiv z.1
  let u := (unitHom Z).hom.app _ z.2.down
  exact eq_of_heq (select_sp Z (ordered p h) ((standard Z.val).val p z.2 h)
    (fun e _ => (stdSimplex.map (lastLower p h e) ▷ _) ≫ family one Z u)
    (fun e v => (sp Z).nat z.2.down (lastLower p h e)))

lemma weak_sp (Z : Space.{u}) : Mot.WeakEquivalence (sp Z).into := by
  rw [into_sp]
  have := Z.property
  have := MotMappingEnriched.liftKan Z.val
  have : (sp Z).E.KanComplex := MotMappingEnriched.kan (pt one) (pt Z)
  have : (up.obj (Mapping one.val Z.val)).KanComplex := MotMappingEnriched.liftedKan one Z
  apply (MotKan.weakIso _).mpr
  exact (MotKan.anodyneIso _ (SSet.anodyneExtensions.of_isIso _)).comp
    ((MotKan.weakIso _).mp (MotMappingEnriched.weak_of_boundary _
      (MotMappingEnriched.Resolution.reverse_test (pt one) (pt Z))))

variable (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]

def into : up.obj (maps C D) ⟶ mappingSpace (Coherent.point C) (Coherent.point D) := (cat C D).into

lemma into_panel : Hom.panel (into C D) = (cat C D).strip (standard (maps C D)) :=
  (cat C D).panel _

theorem weak : Mot.WeakEquivalence (into C D) := by
  let Z : Space.{u} := ⟨maps C D,coreKan⟩
  have : (maps C D).KanComplex := Z.property
  have := MotMappingEnriched.liftKan (maps C D)
  have : (cat C D).E.KanComplex := (Hom.kan (Coherent.point C) (Coherent.point D)).1
  have : (sp Z).E.KanComplex := MotMappingEnriched.kan (pt one) (pt Z)
  change Mot.WeakEquivalence (cat C D).into
  rw [← (sp Z).change_into (cat C D)]
  apply (MotKan.weakIso _).mpr
  exact ((MotKan.weakIso _).mp (weak_sp Z)).comp
    (MotKan.anodyneIso _ (SSet.anodyneExtensions.of_isIso _))

end Source

end GeoVolumeTwo.MotSegalFullyFaithful

namespace GeoVolumeTwo.MotSegalFullyFaithful
open Mot MotCategoriesComparison MotCategoriesQuasi MotMappingCore.Pointwise

variable {A B C D T U : SSet.{u}}

def raw (A : SSet.{u}) (k : T ⟶ maps C D) : A ⊗ (maps A C ⊗ T) ⟶ D :=
  CartesianMonoidalCategory.lift
    (uncurry (fst _ _ ≫ (core _).ι))
    (snd _ _ ≫ snd _ _) ≫ uncurry (k ≫ (core _).ι)

variable [C.Quasicategory] [D.Quasicategory]

def composeCore (A : SSet.{u}) : maps A C ⊗ maps C D ⟶ maps A D := by
  have : (maps A C).KanComplex := coreKan
  have : (maps C D).KanComplex := coreKan
  have : (maps A C ⊗ maps C D).KanComplex := MotMappingCore.productKan
  exact toCore (curry (raw A (𝟙 (maps C D)))) (fun e =>
    good_map _ (Comparison.kanGood _ e))

lemma compose_formula (A : SSet.{u}) (k : T ⟶ maps C D) :
    uncurry ((maps A C ◁ k) ≫ composeCore A ≫ (core _).ι) = raw A k := by
  change uncurry ((maps A C ◁ k) ≫ curry (raw A (𝟙 (maps C D)))) = _
  rw [uncurry_natural_left,uncurry_curry]
  unfold raw
  rw [← Category.assoc,comp_lift,← uncurry_natural_left]
  rw [uncurry_natural_left k]
  rfl

lemma compose_pre (a : B ⟶ A) (k : T ⟶ maps C D) :
    (mapCore ((pre a).app C) ▷ T) ≫ (maps B C ◁ k) ≫ composeCore B =
      (maps A C ◁ k) ≫ composeCore A ≫ mapCore ((pre a).app D) := by
  apply (cancel_mono (core (Mapping B D)).ι).mp
  apply uncurry_injective
  simp only [Category.assoc]
  change uncurry (_ ≫ _ ≫ _ ≫ _) =
    uncurry (((maps A C ◁ k) ≫ composeCore A ≫ (core _).ι) ≫ (pre a).app D)
  rw [uncurry_natural_left,compose_formula,uncurry_pre_app,compose_formula]
  unfold raw
  rw [← Category.assoc,← Category.assoc,comp_lift,comp_lift,← uncurry_natural_left,
    ← uncurry_pre_app]
  rfl

def extend (k : T ⟶ maps C D) : Transformation C D T where
  app i := (_ ◁ k) ≫ composeCore (stdSimplex.obj i.unop)
  natural a := compose_pre (stdSimplex.map a.unop) k

def extensionMap (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    maps C D ⟶ transformations C D where
  app _ := ↾fun x => extend (SSet.yonedaEquiv.symm x)
  naturality := by
    intro i j a
    ext x : 3
    apply Transformation.ext
    funext n
    change (_ ◁ SSet.yonedaEquiv.symm ((maps C D).map a.unop.op x)) ≫ _ =
      (_ ◁ stdSimplex.map a.unop) ≫ (_ ◁ SSet.yonedaEquiv.symm x) ≫ _
    erw [← SSet.yonedaEquiv_symm_naturality_left,MonoidalCategory.whiskerLeft_comp,Category.assoc]

def namedCore (x : A ⟶ C) : Vertex (maps A C) :=
  (vertexCore (Mapping A C)).symm (Named x)

omit [C.Quasicategory] in
lemma named_pre (a : B ⟶ A) (x : A ⟶ C) :
    (mapCore ((pre a).app C)).app _ (namedCore x) = namedCore (a ≫ x) := by
  apply Subtype.ext
  have e : name x ≫ (pre a).app C = name (a ≫ x) := by
    apply uncurry_injective
    rw [uncurry_pre_app]
    unfold name
    rw [uncurry_curry,uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) PUnit.unit

def sample (x : A ⟶ C) (T : SSet.{u}) : T ⟶ maps A C ⊗ T :=
  CartesianMonoidalCategory.lift (SSet.const (namedCore x)) (𝟙 _)

def restrictFamily (f : Transformation C D T) : Weighted.Cone C D T where
  component x := sample x T ≫ f.app _
  natural a x := by
    have e : sample (stdSimplex.map a ≫ x) T =
        sample x T ≫ ((gamma.obj C).map a.op ▷ T) := by
      apply CartesianMonoidalCategory.hom_ext
      · erw [Category.assoc,whiskerRight_fst,← Category.assoc]
        unfold sample
        rfl
      · rfl
    erw [e,Category.assoc,f.natural,Category.assoc]
    rfl

def restrictMap (C D : SSet.{u}) : transformations C D ⟶ Weighted.sections C D where
  app _ := ↾fun f => restrictFamily f
  naturality := by
    intro i j a
    ext f : 3
    apply Weighted.Cone.ext
    funext n x
    change sample x _ ≫ (_ ◁ stdSimplex.map a.unop) ≫ f.app _ =
      stdSimplex.map a.unop ≫ sample x _ ≫ f.app _
    rfl

lemma restricted_extend (k : T ⟶ maps C D) (x : A ⟶ C) :
    sample x T ≫ (maps A C ◁ k) ≫ composeCore A =
      k ≫ mapCore ((pre x).app D) := by
  apply (cancel_mono (core (Mapping A D)).ι).mp
  apply uncurry_injective
  simp only [Category.assoc]
  change uncurry (_ ≫ _ ≫ _ ≫ _) =
    uncurry ((k ≫ (core _).ι) ≫ (pre x).app D)
  rw [uncurry_natural_left,compose_formula,uncurry_pre_app,raw,← Category.assoc,
    comp_lift,← uncurry_natural_left]
  have h : sample x T ≫ fst _ _ ≫ (core _).ι = SSet.const (Named x) := by
    rw [← Category.assoc,sample,lift_fst,SSet.const_comp]
    rfl
  rw [h,MotMappingCore.constName,name,uncurry_natural_left,uncurry_curry]
  rfl

/-- Restricting the extension to discrete simplices gives the usual cone. -/
theorem extension_components {n m : SimplexCategory} (z : (maps C D).obj (op n))
    (x : stdSimplex.obj m ⟶ C) :
    ((extensionMap C D ≫ restrictMap C D).app (op n) z).component x =
      SSet.yonedaEquiv.symm z ≫ mapCore ((pre x).app D) :=
  restricted_extend _ _

omit [C.Quasicategory] [D.Quasicategory] in
lemma tensor_ext {f g : C ⊗ T ⟶ D}
    (h : ∀ {m : SimplexCategory} (x : stdSimplex.obj m ⟶ C),
      (x ▷ T) ≫ f = (x ▷ T) ≫ g) : f = g := by
  ext j p
  let x := SSet.yonedaEquiv.symm p.1
  let t : (stdSimplex.obj j.unop ⊗ T : SSet.{u}).obj j :=
    (SSet.yonedaEquiv (𝟙 (stdSimplex.obj j.unop)),p.2)
  have r : (x ▷ T).app j t = p :=
    Prod.ext (SSet.yonedaEquiv_symm_app_id p.1) rfl
  rw [← r]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h x) j) t

omit [C.Quasicategory] [D.Quasicategory] in
lemma detectSimplexes {f g : T ⟶ maps C D}
    (h : ∀ {m : SimplexCategory} (x : stdSimplex.obj m ⟶ C),
      f ≫ mapCore ((pre x).app D) = g ≫ mapCore ((pre x).app D)) : f = g := by
  apply (cancel_mono (core (Mapping C D)).ι).mp
  apply uncurry_injective
  apply tensor_ext
  intro m x
  have q := congrArg (fun f => uncurry (f ≫ (core _).ι)) (h x)
  change uncurry ((f ≫ (core _).ι) ≫ (pre x).app D) =
    uncurry ((g ≫ (core _).ι) ≫ (pre x).app D) at q
  rw [uncurry_pre_app,uncurry_pre_app] at q
  exact q

theorem extension_mono : Mono (extensionMap C D) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro z w e
  apply SSet.yonedaEquiv.symm.injective
  apply detectSimplexes
  intro m x
  have h := congrArg (fun f => (restrictFamily f).component x) e
  change ((extensionMap C D ≫ restrictMap C D).app (op n.unop) z).component x =
    ((extensionMap C D ≫ restrictMap C D).app (op n.unop) w).component x at h
  rw [extension_components,extension_components] at h
  exact h

/-- The component formula allows the shared weighted comparison to be plugged in
without choosing a second realization of its inverse. -/
theorem composite_eq (e : maps C D ≅ Weighted.sections C D)
    (he : ∀ {n m : SimplexCategory} (z : (maps C D).obj (op n)) (x : stdSimplex.obj m ⟶ C),
      (e.hom.app (op n) z).component x =
        SSet.yonedaEquiv.symm z ≫ mapCore ((pre x).app D)) :
    extensionMap C D ≫ restrictMap C D = e.hom := by
  ext n z : 4
  apply Weighted.Cone.ext
  funext m x
  exact (extension_components z x).trans (he z x).symm

section
variable {A C D : SSet.{u}} {m : SimplexCategory}

lemma read_core (z : (maps A C).obj (op m)) :
    Coherent.read z = (β_ (stdSimplex.obj m) A).hom ≫
      uncurry (SSet.yonedaEquiv.symm z ≫ (core _).ι) := by
  erw [SSet.yonedaEquiv_symm_comp]
  rfl

variable [C.Quasicategory] [D.Quasicategory]

lemma read_extended (z : (maps A C).obj (op m)) (t : (maps C D).obj (op m)) :
    Coherent.read (((maps A C ◁ SSet.yonedaEquiv.symm t) ≫ composeCore A).app _
      (z, stdSimplex.objEquiv.symm (𝟙 m))) =
    CartesianMonoidalCategory.lift (fst _ _) (Coherent.read z) ≫ Coherent.read t := by
  erw [read_core, ← SSet.yonedaEquiv_symm_comp, Category.assoc, uncurry_natural_left,
    Category.assoc, compose_formula]
  unfold raw
  erw [← Category.assoc (A ◁ _), comp_lift, ← uncurry_natural_left]
  erw [← Category.assoc (SSet.yonedaEquiv.symm _), SSet.yonedaEquiv_symm_comp,
    ← Category.assoc (A ◁ _), whiskerLeft_snd, Category.assoc (snd A _), SSet.yonedaEquiv_symm_comp]
  rw [read_core z, read_core t]
  rfl
end

section Unit
variable {X Y V : SSet.{u}}

lemma recover_named {n : ℕ} (x : Δ[n] ⟶ X) :
    levelVertices n X (namedCore x) = SSet.yonedaEquiv x := by
  erw [levelVertices_apply]

lemma unit_app {m : SimplexCategory} (x : stdSimplex.obj m ⟶ X)
    (j : SimplexCategoryᵒᵖ) (v : V.obj j) :
    ((Reedy.unit X).app (op m)).app j ((SSet.yonedaEquiv (X := X) (n := m)) x) =
      (SSet.const (X := V) (namedCore x)).app j v := by
  have h : (levelVertices m.len X).symm (SSet.yonedaEquiv x) = namedCore x :=
    (levelVertices m.len X).symm_apply_eq.mpr (recover_named x).symm
  change (maps (stdSimplex.obj m) X).map (j.unop.const ⦋0⦌ 0).op
    ((levelVertices m.len X).symm (SSet.yonedaEquiv x)) = _
  rw [h]
  rfl

def preUnit (f : Transformation X Y V) (i : SimplexCategoryᵒᵖ) :
    (Strict.weight X).obj i ⊗ V ⟶ (gamma.obj Y).obj i :=
  ((Reedy.unit X).app i ▷ V) ≫ f.app i

def testPoint {m : SimplexCategory} (x : stdSimplex.obj m ⟶ X)
    {j : SimplexCategoryᵒᵖ} (v : V.obj j) :
    ((Strict.weight X).obj (op m) ⊗ V).obj j :=
  ((SSet.yonedaEquiv (X := X) (n := m)) x,v)

lemma preUnit_eval (f : Transformation X Y V) {m : SimplexCategory}
    (x : stdSimplex.obj m ⟶ X) {j : SimplexCategoryᵒᵖ} (v : V.obj j) :
    (preUnit f (op m)).app j (testPoint x v) =
      ((restrictFamily f).component x).app j v := by
  have w : ((Reedy.unit X).app (op m) ▷ V).app j (testPoint x v) = (sample x V).app j v :=
    Prod.ext (unit_app x j v) rfl
  exact congrArg (fun z => (f.app (op m)).app j z) w

lemma restriction_iff (f g : Transformation X Y V) :
    restrictFamily f = restrictFamily g ↔ ∀ i, preUnit f i = preUnit g i := by
  constructor
  · intro h i
    ext j p
    let x := (SSet.yonedaEquiv (X := X) (n := i.unop)).symm p.1
    have w : testPoint x p.2 = p := Prod.ext (Equiv.apply_symm_apply _ _) rfl
    have k := preUnit_eval f x p.2
    rw [h,← preUnit_eval g] at k
    rw [w] at k
    exact k
  · intro h
    apply Weighted.Cone.ext
    funext m x
    ext j v
    have k := preUnit_eval f x v
    rw [h] at k
    exact k.symm.trans (preUnit_eval g x v)

end Unit

/-! The two projections from the square of a parameter simplex give
the identity and extension after restriction. Both deform to the
pointwise maximum. Evaluating on arbitrary weights allows the second
coordinate to be used as part of the input simplicial set. -/
namespace Rows
open Weighted Coherent
variable {m n k : SimplexCategory}

/-- Extend the operation on representables to all simplicial sets using the
universal property of compatible families over the simplices of A. -/
def allCone (F : Transformation C D T) (A : SSet.{u}) :
    Cone A D (maps A C ⊗ T) where
  component x := (restrictAlong C x ▷ T) ≫ F.app _
  natural a x := by
    rw [restrict_comp,comp_whiskerRight]
    exact congrArg (fun f => (restrictAlong C x ▷ T) ≫ f) (F.natural a.op)

def allApp (F : Transformation C D T) (A : SSet.{u}) :
    maps A C ⊗ T ⟶ maps A D :=
  assemble (allCone F A)

omit [C.Quasicategory] in
lemma all_fac (F : Transformation C D T) (x : stdSimplex.obj m ⟶ A) :
    allApp F A ≫ restrictAlong D x = (restrictAlong C x ▷ T) ≫ F.app _ :=
  assemble_fac (allCone F A) x

omit [C.Quasicategory] in
lemma all_natural (F : Transformation C D T) (i : B ⟶ A) :
    (restrictAlong C i ▷ T) ≫ allApp F B = allApp F A ≫ restrictAlong D i := by
  apply detectSimplexes
  intro m x
  change _ ≫ restrictAlong D x = _ ≫ restrictAlong D x
  rw [Category.assoc,all_fac,Category.assoc,← restrict_comp,all_fac,restrict_comp,
    comp_whiskerRight]
  rfl

omit [C.Quasicategory] in
lemma all_std (F : Transformation C D T) (m : SimplexCategory) :
    allApp F (stdSimplex.obj m) = F.app (op m) := by
  have h := all_fac F (𝟙 (stdSimplex.obj m))
  unfold restrictAlong at h
  rw [pre_id] at h
  exact h

omit [C.Quasicategory] in
lemma all_change (F : Transformation C D T) (f : U ⟶ T) (A : SSet.{u}) :
    allApp (changeParameter F f) A = (_ ◁ f) ≫ allApp F A := by
  apply detectSimplexes
  intro m x
  change _ ≫ restrictAlong D x = _ ≫ restrictAlong D x
  rw [all_fac,Category.assoc,all_fac]
  rfl

def restrict (F : Transformation C D T) : T ⟶ maps C D := assemble (restrictFamily F)

omit [C.Quasicategory] in
lemma sample_pre (i : A ⟶ C) (x : B ⟶ A) :
    sample i T ≫ (restrictAlong C x ▷ T) = sample (x ≫ i) T := by
  apply CartesianMonoidalCategory.hom_ext
  · erw [Category.assoc,whiskerRight_fst,← Category.assoc]
  · rfl

omit [C.Quasicategory] in
lemma all_sample (F : Transformation C D T) (i : A ⟶ C) :
    sample i T ≫ allApp F A = restrict F ≫ restrictAlong D i := by
  apply detectSimplexes
  intro m x
  change _ ≫ restrictAlong D x = _ ≫ restrictAlong D x
  have r : (restrict F ≫ restrictAlong D i) ≫ restrictAlong D x =
      sample (x ≫ i) T ≫ F.app (op m) := by
    rw [Category.assoc,← restrict_comp,restrict]
    exact assemble_fac (restrictFamily F) _
  refine Eq.trans ?_ r.symm
  have l := congrArg (fun f => sample i T ≫ f) (all_fac F x)
  have k := congrArg (fun f => f ≫ F.app (op m)) (sample_pre (T := T) i x)
  exact l.trans k

omit [C.Quasicategory] in
lemma read_const (i : A ⟶ C) (t : T.obj (op m)) :
    read ((SSet.const (X := T) (namedCore i)).app _ t) = snd _ _ ≫ i := by
  have eq : SSet.yonedaEquiv.symm ((SSet.const (X := T) (namedCore i)).app (op m) t).val =
      toUnit (stdSimplex.obj m) ≫ name i := by
    change SSet.yonedaEquiv.symm ((SSet.const (X := T) (Named i)).app _ t) = _
    rw [← SSet.yonedaEquiv_symm_comp,SSet.comp_const,MotMappingCore.constName]
  change (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm
    ((SSet.const (X := T) (namedCore i)).app (op m) t).val) = _
  rw [eq,name,uncurry_natural_left,uncurry_curry]
  rfl

omit [C.Quasicategory] in
lemma constant_action (F : Transformation C D T) (z : (maps A C).obj (op m))
    (t : T.obj (op m)) (i : A ⟶ C) (h : read z = snd _ _ ≫ i) :
    read ((allApp F A).app _ (z,t)) =
      (stdSimplex.obj m ◁ i) ≫ read ((restrict F).app _ t) := by
  have e : z = (SSet.const (X := T) (namedCore i)).app _ t :=
    read_inj (h.trans (read_const i t).symm)
  rw [e,← read_pre]
  have h₁ : (allApp F A).app _ ((SSet.const (X := T) (namedCore i)).app _ t,t) =
      (restrictAlong D i).app _ ((restrict F).app _ t) := by
    change (sample i T ≫ allApp F A).app _ t = _
    rw [all_sample]
    rfl
  exact congrArg (fun z : (maps A D).obj (op m) => read z) h₁

omit [C.Quasicategory] [D.Quasicategory] in
lemma maps_natural (H : maps A C ⊗ T ⟶ maps A D)
    (z : (maps A C).obj (op m)) (t : T.obj (op m)) (a : n ⟶ m) :
    H.app _ ((maps A C).map a.op z,T.map a.op t) =
      (maps A D).map a.op (H.app _ (z,t)) := by
  let v : (maps A C ⊗ T).obj (op m) := (z,t)
  have e := NatTrans.naturality_apply H a.op v
  exact e

omit [C.Quasicategory] in
lemma horiz_good (F : Transformation C D T) (z : (maps A C).obj (op m))
    (t : T.obj (op m)) (b : Vertex (stdSimplex.{u}.obj m)) (e : A _⦋1⦌)
    (h : Good ((read z).app _ ((stdSimplex.obj m).σ 0 b,e))) :
    Good ((read ((allApp F A).app _ (z,t))).app _ ((stdSimplex.obj m).σ 0 b,e)) := by
  let a := stdSimplex.objEquiv b
  let j := CartesianMonoidalCategory.lift (SSet.const b) (𝟙 A) ≫ read z
  let z' := (maps A C).map a.op z
  let t' := T.map a.op t
  have k : read z' = snd _ _ ≫ j := by
    dsimp only [z']
    rw [read_nat]
    unfold j
    rw [← Category.assoc]
    congr 1
    apply NatTrans.ext; funext l; apply ConcreteCategory.hom_ext; intro w
    refine Prod.ext ?_ rfl
    change stdSimplex.objEquiv.symm (stdSimplex.objEquiv w.1 ≫ a) =
      stdSimplex.objEquiv.symm (l.unop.const ⦋0⦌ 0 ≫ a)
    rw [Subsingleton.elim (stdSimplex.objEquiv w.1) (l.unop.const ⦋0⦌ 0)]
  let y : (Δ[0] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 0)
  have w : Good ((read ((allApp F A).app _ (z',t'))).app _ (y,e)) := by
    rw [constant_action F _ _ j k]
    have hj : j.app _ e = (read z).app _ ((stdSimplex.obj m).σ 0 b,e) := by
      apply congrArg ((read z).app _)
      refine Prod.ext ?_ rfl
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (stdSimplex.obj m).map f.op b)
        (Subsingleton.elim _ _)
    exact mixed _ ((coreFamily_iff _).mp ((restrict F).app _ t').property)
      (SimplexCategory.σ 0) (j.app _ e) (by rw [hj]; exact h)
  have d : (allApp F A).app _ (z',t') =
      (maps A D).map a.op ((allApp F A).app _ (z,t)) :=
    maps_natural (allApp F A) z t a
  rw [d,read_nat] at w
  exact w

omit [C.Quasicategory] in
lemma mixed_action (F : Transformation C D T) (z : (maps A C).obj (op m))
    (t : T.obj (op m)) (y : (stdSimplex.{u}.obj m) _⦋1⦌) (e : A _⦋1⦌)
    (h : ∀ b : Vertex (stdSimplex.{u}.obj m), Good ((read z).app _ ((stdSimplex.obj m).σ 0 b,e))) :
    Good ((read ((allApp F A).app _ (z,t))).app _ (y,e)) := by
  let X := stdSimplex.{u}.obj m
  let s : (X ⊗ A) _⦋2⦌ := (X.σ 1 y,A.σ 0 e)
  have eq : (X ⊗ A).δ 1 s = (y,e) :=
    Prod.ext (δ_comp_σ_self_apply 1 y) (δ_comp_σ_succ_apply 0 e)
  rw [← eq,δ_naturality_apply]
  apply goodComposite
  · rw [← δ_naturality_apply]
    have w : (X ⊗ A).δ 2 s = (y,A.σ 0 (A.δ 1 e)) :=
      Prod.ext (δ_comp_σ_succ_apply 1 y) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e)
    rw [w]
    exact (coreFamily_iff _).mp ((allApp F A).app _ (z,t)).property (stdSimplex.objEquiv y) _
  · rw [← δ_naturality_apply]
    have w : (X ⊗ A).δ 0 s = (X.σ 0 (X.δ 0 y),e) :=
      Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) y) (δ_comp_σ_self_apply 0 e)
    rw [w]
    exact horiz_good F z t _ e (h _)

abbrev S (m : SimplexCategory) := stdSimplex.{u}.obj m
abbrev Shift (m : SimplexCategory) := S.{u} m ⊗ S m ⟶ S m

def reroute (p : Shift.{u} m) (A : SSet.{u}) : S m ⊗ (S m ⊗ A) ⟶ S m ⊗ A where
  app j := ↾fun w => (p.app j (w.1,w.2.1),w.2.2)
  naturality := by
    intro j l a
    ext w
    let v : (S.{u} m ⊗ S m).obj j := (w.1,w.2.1)
    have e := NatTrans.naturality_apply p a v
    exact Prod.ext e rfl

def inflate (p : Shift.{u} m) (z : (maps A C).obj (op m)) :
    (maps (S m ⊗ A) C).obj (op m) :=
  pack (reroute p A ≫ read z) (by
    intro a x
    exact (coreFamily_iff _).mp z.property
      (stdSimplex.objEquiv (p.app _ (stdSimplex.objEquiv.symm a, (S m).σ 0 x.1))) x.2)

def double (m : SimplexCategory) (A : SSet.{u}) : S m ⊗ A ⟶ S m ⊗ (S m ⊗ A) where
  app _ := ↾fun w => (w.1,w.1,w.2)
  naturality := by intros; rfl

def transport (F : Transformation C D T) (p : Shift.{u} m)
    (z : (maps A C).obj (op m)) (t : T.obj (op m)) : (maps A D).obj (op m) :=
  pack (double m A ≫ read ((allApp F _).app _ (inflate p z,t))) (by
    intro a x
    let y : (S.{u} m) _⦋1⦌ := stdSimplex.objEquiv.symm a
    apply mixed_action F (inflate p z) t y (y,A.σ 0 x)
    intro b
    unfold inflate
    erw [read_pack]
    exact (coreFamily_iff _).mp z.property
      (stdSimplex.objEquiv (p.app _ ((S m).σ 0 b,y))) x)

lemma read_inflate (p : Shift.{u} m) (z : (maps A C).obj (op m)) :
    read (inflate p z) = reroute p A ≫ read z :=
  read_pack _ _

lemma read_transport (F : Transformation C D T) (p : Shift.{u} m)
    (z : (maps A C).obj (op m)) (t : T.obj (op m)) :
    read (transport F p z t) = double m A ≫ read ((allApp F _).app _ (inflate p z,t)) :=
  read_pack _ _

omit [C.Quasicategory] in
lemma act_pre (F : Transformation C D T) (i : B ⟶ A)
    (z : (maps A C).obj (op m)) (t : T.obj (op m)) :
    (allApp F B).app _ ((restrictAlong C i).app _ z,t) =
      (restrictAlong D i).app _ ((allApp F A).app _ (z,t)) := by
  let v : (maps A C ⊗ T).obj (op m) := (z,t)
  change ((restrictAlong C i ▷ T) ≫ allApp F B).app _ v = _
  rw [all_natural]
  rfl

lemma transport_pre (F : Transformation C D T) (p : Shift.{u} m)
    (i : B ⟶ A) (z : (maps A C).obj (op m)) (t : T.obj (op m)) :
    transport F p ((restrictAlong C i).app _ z) t =
      (restrictAlong D i).app _ (transport F p z t) := by
  have e : inflate p ((restrictAlong C i).app _ z) =
      (restrictAlong C (S m ◁ i)).app _ (inflate p z) := by
    apply read_inj
    rw [read_inflate,read_pre,read_pre,read_inflate]
    rfl
  apply read_inj
  rw [read_transport,read_pre,read_transport,e,act_pre,read_pre]
  rfl

lemma transport_change (F : Transformation C D T) (f : U ⟶ T) (p : Shift.{u} m)
    (z : (maps A C).obj (op m)) (t : U.obj (op m)) :
    transport (changeParameter F f) p z t = transport F p z (f.app _ t) := by
  apply read_inj
  rw [read_transport,read_transport,all_change]
  rfl

def Related (p : Shift.{u} m) (q : Shift.{u} n) (a : n ⟶ m) : Prop :=
  ∀ (j : SimplexCategoryᵒᵖ) (x y : (S.{u} n).obj j),
    (stdSimplex.map a).app _ (q.app _ (x,y)) =
      p.app _ ((stdSimplex.map a).app _ x,(stdSimplex.map a).app _ y)

lemma transport_nat (F : Transformation C D T) (p : Shift.{u} m) (q : Shift.{u} n)
    (a : n ⟶ m) (h : Related p q a)
    (z : (maps A C).obj (op m)) (t : T.obj (op m)) :
    transport F q ((maps A C).map a.op z) (T.map a.op t) =
      (maps A D).map a.op (transport F p z t) := by
  let i := stdSimplex.map a ▷ A
  have e : inflate q ((maps A C).map a.op z) =
      (restrictAlong C i).app _ ((maps (S m ⊗ A) C).map a.op (inflate p z)) := by
    apply read_inj
    rw [read_inflate,read_nat,read_pre,read_nat,read_inflate]
    ext j w
    exact congrArg (fun u => (read z).app j (u,w.2.2)) (h j w.1 w.2.1)
  have d : (allApp F _).app _ ((maps (S m ⊗ A) C).map a.op (inflate p z),T.map a.op t) =
      (maps (S m ⊗ A) D).map a.op ((allApp F _).app _ (inflate p z,t)) :=
    maps_natural (allApp F _) (inflate p z) t a
  apply read_inj
  rw [read_transport,read_nat,read_transport,e,act_pre,d,read_pre,read_nat]
  rfl

/-- The two routes through the ordered square interpolate between either
projection and the pointwise maximum. Monotonicity also ensures naturality
of the common endpoint for non-injective simplex operators. -/
def blend (r : m ⟶ ⦋1⦌) : Shift.{u} m where
  app _ := ↾fun z => stdSimplex.objMk
    ⟨fun j =>
      let x := stdSimplex.asOrderHom z.1 j
      let y := stdSimplex.asOrderHom z.2 j
      if r.toOrderHom x = 0 then x else max x y, by
      intro j k h
      have hx := (stdSimplex.asOrderHom z.1).monotone h
      have hy := (stdSimplex.asOrderHom z.2).monotone h
      have hr := r.toOrderHom.monotone hx
      dsimp only
      split_ifs with h₀ hk hj
      · exact hx
      · exact hx.trans (le_max_left _ _)
      · exact False.elim (h₀ (le_antisymm (hr.trans_eq hj) (Fin.zero_le _)))
      · exact max_le_max hx hy⟩
  naturality := by intros; rfl

def route (b : Bool) (r : m ⟶ ⦋1⦌) : Shift.{u} m :=
  if b then (β_ _ _).hom ≫ blend r else blend r

lemma blend_nat (r : m ⟶ ⦋1⦌) (a : n ⟶ m) :
    Related.{u} (blend r) (blend (a ≫ r)) a := by
  intro j x y
  apply stdSimplex.ext
  intro k
  let i := stdSimplex.asOrderHom x k
  let l := stdSimplex.asOrderHom y k
  change a.toOrderHom (if r.toOrderHom (a.toOrderHom i) = 0 then i else max i l) =
    if r.toOrderHom (a.toOrderHom i) = 0 then a.toOrderHom i
    else max (a.toOrderHom i) (a.toOrderHom l)
  split
  · rfl
  · exact a.toOrderHom.monotone.map_max

lemma route_nat (b : Bool) (r : m ⟶ ⦋1⦌) (a : n ⟶ m) :
    Related.{u} (route b r) (route b (a ≫ r)) a := by
  cases b
  · exact blend_nat r a
  · exact fun j x y => blend_nat r a j y x

lemma route_zero_true (m : SimplexCategory) :
    route.{u} true (m.const ⦋1⦌ 0) = snd _ _ := by
  ext j w
  apply stdSimplex.ext
  intro i
  rfl

lemma route_zero_false (m : SimplexCategory) :
    route.{u} false (m.const ⦋1⦌ 0) = fst _ _ := by
  ext j w
  apply stdSimplex.ext
  intro i
  rfl

lemma route_one (m : SimplexCategory) :
    route.{u} true (m.const ⦋1⦌ 1) = route false (m.const ⦋1⦌ 1) := by
  ext j w
  apply stdSimplex.ext
  intro i
  exact max_comm (stdSimplex.asOrderHom w.2 i) (stdSimplex.asOrderHom w.1 i)

def deform (F : Transformation C D T) (b : Bool) (r : T ⟶ Δ[1]) : Transformation C D T where
  app i :=
    { app j := ↾fun w => transport F (route b (stdSimplex.objEquiv (r.app j w.2))) w.1 w.2
      naturality := by
        intro j l a
        ext w : 3
        change transport F (route b (stdSimplex.objEquiv (r.app l (T.map a w.2)))) _ _ = _
        rw [NatTrans.naturality_apply]
        exact transport_nat F _ _ a.unop (route_nat b (stdSimplex.objEquiv (r.app j w.2)) a.unop)
          w.1 w.2 }
  natural {i j} a := by
    ext l w : 4
    exact transport_pre F (route b (stdSimplex.objEquiv (r.app l w.2)))
      (stdSimplex.map a.unop) w.1 w.2

def track (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (b : Bool) :
    transformations C D ⊗ Δ[1] ⟶ transformations C D where
  app _ := ↾fun w => deform w.1 b (SSet.yonedaEquiv.symm w.2)
  naturality := by
    intro j l a
    ext w : 3
    apply Transformation.ext
    funext i
    change (deform (changeParameter w.1 (stdSimplex.map a.unop)) b
      (SSet.yonedaEquiv.symm (Δ[1].map a.unop.op w.2))).app i = _
    rw [← SSet.yonedaEquiv_symm_naturality_left]
    ext h v : 4
    let r := stdSimplex.objEquiv ((stdSimplex.map a.unop ≫ SSet.yonedaEquiv.symm w.2).app h v.2)
    exact transport_change w.1 (stdSimplex.map a.unop) (route b r) v.1 v.2

lemma transport_fst (F : Transformation C D T) (z : (maps A C).obj (op m)) (t : T.obj (op m)) :
    transport F (fst _ _) z t = (allApp F A).app _ (z,t) := by
  have e : inflate (fst _ _) z = (restrictAlong C (snd (S m) A)).app _ z := by
    apply read_inj
    rw [read_inflate,read_pre]
    rfl
  apply read_inj
  rw [read_transport,e,act_pre,read_pre]
  rfl

lemma compose_read (z : (maps A C).obj (op m)) (w : (maps C D).obj (op m)) :
    read ((composeCore A).app _ (z,w)) =
      CartesianMonoidalCategory.lift (fst _ _) (read z) ≫ read w := by
  refine Eq.trans ?_ (read_extended z w)
  have h : (SSet.yonedaEquiv.symm w).app _ (stdSimplex.objEquiv.symm (𝟙 m)) = w :=
    SSet.yonedaEquiv_symm_app_id w
  exact congrArg (fun v => read ((composeCore A).app (op m) (z,v))) h.symm

lemma transport_snd (F : Transformation C D T) (z : (maps A C).obj (op m)) (t : T.obj (op m)) :
    transport F (snd _ _) z t = (composeCore A).app _ (z,(restrict F).app _ t) := by
  have e : read (inflate (snd _ _) z) = snd _ _ ≫ read z := by
    rw [read_inflate]
    rfl
  apply read_inj
  rw [read_transport,constant_action F _ t (read z) e,compose_read]
  rfl

def retraction (C D : SSet.{u}) [D.Quasicategory] :
    transformations C D ⟶ maps C D :=
  restrictMap C D ≫ comparison.inv

lemma section_eq : extensionMap C D ≫ retraction C D = 𝟙 _ := by
  let e : maps C D ≅ Weighted.sections C D := comparison
  change extensionMap C D ≫ restrictMap C D ≫ e.inv = _
  rw [← Category.assoc,composite_eq e (by intros; rfl),Iso.hom_inv_id]

omit [C.Quasicategory] in
lemma retraction_app (F : Transformation C D (S n)) :
    SSet.yonedaEquiv.symm ((retraction C D).app (op n) F) = restrict F := by
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (restrict F)) = _
  exact Equiv.symm_apply_apply _ _

lemma start_left : ι₀ ≫ track C D false = 𝟙 _ := by
  ext n F : 4
  apply Transformation.ext
  funext i
  ext m p : 4
  change transport F (route false (m.unop.const ⦋1⦌ 0)) p.1 p.2 =
    (F.app i).app _ (p.1,p.2)
  rw [route_zero_false]
  refine (transport_fst (A := S i.unop) (m := m.unop) F p.1 p.2).trans ?_
  erw [all_std F i.unop]
  rfl

lemma start_right : ι₀ ≫ track C D true = retraction C D ≫ extensionMap C D := by
  ext n F : 4
  apply Transformation.ext
  funext i
  ext m p : 4
  change transport F (route true (m.unop.const ⦋1⦌ 0)) p.1 p.2 =
    (composeCore _).app _ (p.1,(SSet.yonedaEquiv.symm
      ((retraction C D).app (op n.unop) F)).app _ p.2)
  rw [route_zero_true]
  refine (transport_snd (A := S i.unop) (m := m.unop) F p.1 p.2).trans ?_
  rw [retraction_app (n := n.unop) F]
  rfl

lemma join : ι₁ ≫ track C D true = ι₁ ≫ track C D false := by
  ext n F : 4
  apply Transformation.ext
  funext i
  ext m p : 4
  change transport F (route true (m.unop.const ⦋1⦌ 1)) p.1 p.2 =
    transport F (route false (m.unop.const ⦋1⦌ 1)) p.1 p.2
  rw [route_one]

open MotMappingCopowers (isoOfInverse addInterval relMap)

lemma weak_of_zigzag {A B : SSet.{u}} [A.KanComplex] [(up.obj B).KanComplex]
    (f : A ⟶ B) (g : B ⟶ A) (H K : B ⊗ Δ[1] ⟶ B) (h : f ≫ g = 𝟙 _)
    (h₀ : ι₀ ≫ H = 𝟙 _) (k₀ : ι₀ ≫ K = g ≫ f) (join : ι₁ ≫ K = ι₁ ≫ H) :
    Mot.WeakEquivalence (up.map f) := by
  have : (up.obj A).KanComplex := MotMappingEnriched.liftKan A
  apply isoOfInverse _ (up.map g)
  · rw [← Functor.map_comp, h, up.map_id]
    exact .refl _
  · rw [← Functor.map_comp, ← up.map_id B]
    refine relMap up.map ?_ (.trans _ (ι₁ ≫ H) _ (.rel _ _ ⟨K,k₀,join⟩)
      (.symm _ _ (.rel _ _ ⟨H,h₀,rfl⟩)))
    rintro _ _ ⟨P,rfl,rfl⟩
    exact ⟨addInterval P,rfl,rfl⟩
end Rows

theorem liftedExtension [(up.obj (transformations C D)).KanComplex] :
    Mot.WeakEquivalence (up.map (extensionMap C D)) := by
  have : (maps C D).KanComplex := coreKan
  exact Rows.weak_of_zigzag _ (Rows.retraction C D) (Rows.track C D false)
    (Rows.track C D true) Rows.section_eq Rows.start_left Rows.start_right Rows.join

end GeoVolumeTwo.MotSegalFullyFaithful

namespace GeoVolumeTwo.MotSegalFullyFaithful.Injective
open scoped SSet.modelCategoryQuillen
open MotCategoriesComparison MotSegalFlagResolution

/-! At level n, prescribe the map on the image and all degeneracies.
The fixed subcomplexes of collapsing operators describe their union
and its intersections. Their relative inclusions are retracts of the
original objectwise anodyne map. -/
open HomotopicalAlgebra MotMappingEnriched.Faces

variable {A B Y : Diagram.{u}} {n : ℕ}
abbrev atN (B : Diagram.{u}) (n : ℕ) := B.obj (op ⦋n⦌)

lemma covered_of_projection {U V : SSet.{u}} {f : U ⟶ V} (hf : anodyneExtensions f)
    (P : V.Subcomplex) (p : V ⟶ V) (q : U ⟶ U) (e : q ≫ f = f ≫ p)
    (im : ∀ m x, p.app m x ∈ P.obj m) (fix : P.ι ≫ p = P.ι) :
    Covered (Subcomplex.range f) P := by
  let T := Subcomplex.range f ⊓ P
  let j : T.toSSet ⟶ P.toSSet := Subcomplex.homOfLE inf_le_right
  let r := Subcomplex.lift p (B := P) (by rintro m _ ⟨x,rfl⟩; apply im)
  let i := Subcomplex.lift (q ≫ f) (B := T) (by
    rintro m _ ⟨x,rfl⟩
    refine ⟨⟨q.app _ x,rfl⟩,?_⟩
    change (q ≫ f).app m x ∈ P.obj m
    rw [e]
    apply im)
  have : Mono f := MotMappingColimits.anodyneMono _ hf
  let k : T.toSSet ⟶ U := Subcomplex.homOfLE
    (show T ≤ Subcomplex.range f from inf_le_left) ≫ inv (Subcomplex.toRange f)
  have kf : k ≫ f = j ≫ P.ι := by
    unfold k
    change (_ ≫ inv (Subcomplex.toRange f)) ≫ (Subcomplex.toRange f ≫ (Subcomplex.range f).ι) = _
    rw [Category.assoc,IsIso.inv_hom_id_assoc]
    rfl
  have ij : i ≫ j = f ≫ r := by
    apply (cancel_mono P.ι).mp
    exact e
  have pr : P.ι ≫ r = 𝟙 _ := by
    apply (cancel_mono P.ι).mp
    rw [Category.id_comp]
    exact fix
  refine ⟨inf_le_right,?_⟩
  intro E S g hg
  have := hf g hg
  constructor
  intro a b sq
  change CommSq a j g b at sq
  have t : CommSq (i ≫ a) f g (r ≫ b) :=
    ⟨by rw [Category.assoc,sq.w,← Category.assoc,ij,Category.assoc]⟩
  have ki : k ≫ i = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [Category.assoc,ij,← Category.assoc,kf,Category.assoc,pr,Category.comp_id,Category.id_comp]
  exact ⟨⟨P.ι ≫ t.lift,by
    change j ≫ _ ≫ _ = _
    rw [← Category.assoc,← kf,Category.assoc,t.fac_left,← Category.assoc,ki,Category.id_comp],
    by rw [Category.assoc,t.fac_right,← Category.assoc,pr,Category.id_comp]⟩⟩

abbrev Collapse (n : ℕ) :=
  { e : ⦋n⦌ ⟶ ⦋n⦌ // e ≠ 𝟙 _ ∧ ∀ i, e.toOrderHom i ≤ i }

def fixed (B : Diagram.{u}) (s : Set (Collapse n)) : (atN B n).Subcomplex where
  obj m := {x | ∀ e : Collapse n, e ∉ s → (B.map e.val.op).app m x = x}
  map a x hx e he := by rw [NatTrans.naturality_apply,hx e he]

lemma fixed_covered {f : A ⟶ B} (hf : anodyneExtensions (f.app (op ⦋n⦌)))
    (s : Set (Collapse n)) :
    Covered (Subcomplex.range (f.app (op ⦋n⦌))) (fixed B s) := by
  let S : Set (⦋n⦌ ⟶ ⦋n⦌) := {e | (fixed B s).ι ≫ B.map e.op = (fixed B s).ι}
  have h : (𝟙 _ : ⦋n⦌ ⟶ ⦋n⦌) ∈ S := by simp [S]
  obtain ⟨e,he,hm⟩ := S.toFinite.exists_minimalFor (fun e => e.toOrderHom) S ⟨_,h⟩
  refine covered_of_projection hf _ (B.map e.op) (A.map e.op) (f.naturality _) ?_ he
  intro m x a ha
  have v : (a.val ≫ e) ∈ S := by
    have t : (fixed B s).ι ≫ B.map a.val.op = (fixed B s).ι := by
      ext j z
      exact z.property a ha
    change (fixed B s).ι ≫ B.map (a.val ≫ e).op = _
    rw [op_comp,B.map_comp,← Category.assoc,show (fixed B s).ι ≫ B.map e.op = _ from he,t]
  have g : (a.val ≫ e).toOrderHom ≤ e.toOrderHom :=
    fun i => e.toOrderHom.monotone (a.property.2 i)
  have eq : a.val ≫ e = e := SimplexCategory.Hom.ext _ _ (le_antisymm g (hm v g))
  rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← B.map_comp,← op_comp,eq]

def degens (B : Diagram.{u}) (n : ℕ) : (atN B n).Subcomplex where
  obj m := {x | ∃ (i : ℕ) (_ : i < n) (a : ⦋n⦌ ⟶ ⦋i⦌) (_ : Epi a)
    (y : (atN B i).obj m), (B.map a.op).app m y = x}
  map a := by
    rintro x ⟨i,h,p,hp,y,rfl⟩
    exact ⟨i,h,p,hp,_,NatTrans.naturality_apply (B.map p.op) a y⟩

open CategoryTheory.Limits

lemma collapse_exists {i : ℕ} (h : i < n) (a : ⦋n⦌ ⟶ ⦋i⦌) :
    ∃ e : Collapse n, e.val ≫ a = a := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨j,b,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective a (by
      rw [← SimplexCategory.mono_iff_injective]
      intro m
      exact (Nat.not_le.mpr h) (SimplexCategory.le_of_mono a))
    refine ⟨⟨SimplexCategory.σ j ≫ SimplexCategory.δ j.succ,?_,?_⟩,?_⟩
    · intro eq
      have g := SimplexCategory.congr_toOrderHom_apply eq j.succ
      change j.succ.succAbove (j.predAbove j.succ) = j.succ at g
      rw [Fin.predAbove_succ_self,Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at g
      exact Fin.castSucc_lt_succ.ne g
    · intro l
      change j.succ.succAbove (j.predAbove l) ≤ l
      by_cases e : l = j.succ
      · rw [e,Fin.predAbove_succ_self,Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
        exact Fin.castSucc_lt_succ.le
      · exact (Fin.succ_succAbove_predAbove e).le
    · dsimp only
      rw [Category.assoc,← Category.assoc (SimplexCategory.δ j.succ),
        SimplexCategory.δ_comp_σ_succ,Category.id_comp]

lemma img_lt {m : SimplexCategory} (a : m ⟶ ⦋n⦌) (h : ¬ Epi a) : (image a).len < n := by
  have e : (image a).len ≤ n := SimplexCategory.len_le_of_mono (image.ι a)
  refine e.lt_of_ne (fun eq => h ?_)
  have : IsIso (image.ι a) := (SimplexCategory.isIso_iff_of_mono _).mpr eq
  rw [← image.fac a]
  infer_instance

open Classical in
lemma degens_eq (B : Diagram.{u}) (n : ℕ) [Fintype (Collapse n)] :
    degens B n = (Finset.univ.image (fun e : Collapse n => ({e} : Set (Collapse n))ᶜ)).sup (fixed B) := by
  classical
  ext m x
  simp only [Finset.sup_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,h,a,_,y,rfl⟩
    obtain ⟨e,w⟩ := collapse_exists h a
    refine ⟨_,⟨e,rfl⟩,?_⟩
    intro d hd
    have : d = e := by simpa using hd
    subst d
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← B.map_comp,← op_comp,w]
  · rintro ⟨_,⟨e,rfl⟩,h⟩
    have he : ¬ Epi e.val := fun H => e.property.1 (SimplexCategory.eq_id_of_epi e.val)
    refine ⟨_,img_lt _ he,factorThruImage e.val,inferInstance,
      (B.map (image.ι e.val).op).app m x,?_⟩
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← B.map_comp,← op_comp,image.fac]
    exact h e (by simp)

def latch (f : A ⟶ B) (n : ℕ) : (atN B n).Subcomplex :=
  Subcomplex.range (f.app (op ⦋n⦌)) ⊔ degens B n

lemma latch_anodyne {f : A ⟶ B} (hf : anodyneExtensions (f.app (op ⦋n⦌))) :
    anodyneExtensions (latch f n).ι := by
  classical
  let _ := Fintype.ofFinite (Collapse n)
  have : Mono (f.app (op ⦋n⦌)) := MotMappingColimits.anodyneMono _ hf
  unfold latch
  rw [degens_eq]
  refine relative _ _ ?_ _ (fun _ _ _ _ => fixed_covered hf _) ?_
  · intro s t
    ext m x
    change (∀ e, e ∉ s ∩ t → _) ↔ (∀ e, e ∉ s → _) ∧ (∀ e, e ∉ t → _)
    simp only [Set.mem_inter_iff]
    grind
  · exact MotMappingEnriched.cancel_anodyne _ _ (anodyneExtensions.of_isIso
      (Subcomplex.toRange (f.app (op ⦋n⦌)))) hf

structure Stage (f : A ⟶ B) (q : A ⟶ Y) (n : ℕ) where
  val : ∀ i, i < n → (atN B i ⟶ atN Y i)
  fac : ∀ i h, f.app (op ⦋i⦌) ≫ val i h = q.app _
  nat : ∀ {i j} hi hj (a : ⦋i⦌ ⟶ ⦋j⦌),
    B.map a.op ≫ val i hi = val j hj ≫ Y.map a.op

namespace Stage
variable {f : A ⟶ B} {q : A ⟶ Y} (F : Stage f q n)
variable {i j : ℕ} {m l : SimplexCategoryᵒᵖ}

lemma nat_apply (hi : i < n) (hj : j < n) (a : ⦋i⦌ ⟶ ⦋j⦌) (x : (atN B j).obj m) :
    (F.val i hi).app _ ((B.map a.op).app m x) = (Y.map a.op).app m ((F.val j hj).app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.nat hi hj a) m) x

abbrev row (B : Diagram.{u}) (m : SimplexCategoryᵒᵖ) : SSet.{u} :=
  B ⋙ (evaluation _ _).obj m

lemma epi_unique (hi : i < n) (hj : j < n) (a : ⦋n⦌ ⟶ ⦋i⦌) (b : ⦋n⦌ ⟶ ⦋j⦌)
    [Epi a] [Epi b] (x : (atN B i).obj m) (y : (atN B j).obj m)
    (h : (B.map a.op).app m x = (B.map b.op).app m y) :
    (Y.map a.op).app m ((F.val i hi).app _ x) =
    (Y.map b.op).app m ((F.val j hj).app _ y) := by
  obtain ⟨r,c,hc,u,hu⟩ := (row B m).exists_nonDegenerate (n := i) x
  obtain ⟨s,d,hd,v,hv⟩ := (row B m).exists_nonDegenerate (n := j) y
  have hr := lt_of_le_of_lt (SimplexCategory.le_of_epi c) hi
  have hs := lt_of_le_of_lt (SimplexCategory.le_of_epi d) hj
  change x = (B.map c.op).app m u.val at hu
  change y = (B.map d.op).app m v.val at hv
  subst x
  subst y
  rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← B.map_comp,← op_comp,
      ← ConcreteCategory.comp_apply,← NatTrans.comp_app,← B.map_comp,← op_comp] at h
  have hs' := (row B m).unique_nonDegenerate_dim _ (a ≫ c) u rfl (b ≫ d) v h
  subst s
  have hv' := (row B m).unique_nonDegenerate_simplex _ (a ≫ c) u rfl (b ≫ d) v h
  have ha := (row B m).unique_nonDegenerate_map _ (a ≫ c) u rfl (b ≫ d) v h
  subst v
  rw [F.nat_apply hi hr,F.nat_apply hj hs,
    ← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Y.map_comp,← op_comp,ha,op_comp,Y.map_comp,NatTrans.comp_app,ConcreteCategory.comp_apply]

lemma overlap (hi : i < n) (a : ⦋n⦌ ⟶ ⦋i⦌) [Epi a] (x : (atN B i).obj m)
    (y : (atN A n).obj m)
    (h : (B.map a.op).app m x = (f.app _).app m y) (hf : Mono (f.app (op ⦋n⦌))) :
    (Y.map a.op).app m ((F.val i hi).app _ x) = (q.app _).app m y := by
  have := isSplitEpi_of_epi a
  let r := section_ a
  have ra : r ≫ a = 𝟙 _ := IsSplitEpi.id a
  have v : (f.app _).app m ((A.map r.op).app m y) = x := by
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,f.naturality,
      NatTrans.comp_app,ConcreteCategory.comp_apply,← h,
      ← ConcreteCategory.comp_apply,← NatTrans.comp_app,← B.map_comp,← op_comp,ra]
    simp
  have w : (A.map a.op).app m ((A.map r.op).app m y) = y := by
    apply (mono_iff_injective ((f.app _).app m)).mp (inferInstance)
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,f.naturality,
      NatTrans.comp_app,ConcreteCategory.comp_apply,v,h]
  have r1 := ConcreteCategory.congr_hom (NatTrans.congr_app (F.fac i hi) m) ((A.map r.op).app m y)
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply] at r1
  rw [← v,r1,
    ← ConcreteCategory.comp_apply,← NatTrans.comp_app,← q.naturality,
    NatTrans.comp_app,ConcreteCategory.comp_apply,w]

def Assigned (x : (atN B n).obj m) (y : (atN Y n).obj m) : Prop :=
  (∃ a, (f.app _).app m a = x ∧ (q.app _).app m a = y) ∨
  ∃ (i : ℕ) (h : i < n) (a : ⦋n⦌ ⟶ ⦋i⦌) (_ : Epi a) (b : (atN B i).obj m),
    (B.map a.op).app m b = x ∧ (Y.map a.op).app m ((F.val i h).app m b) = y

lemma assigned (x : (latch f n).toSSet.obj m) : ∃ y, F.Assigned x.val y := by
  rcases x.property with ⟨a,h⟩|⟨i,hi,a,e,b,h⟩
  · exact ⟨_,Or.inl ⟨a,h,rfl⟩⟩
  · exact ⟨_,Or.inr ⟨i,hi,a,e,b,h,rfl⟩⟩

variable (hf : Mono (f.app (op ⦋n⦌)))
include hf in
lemma unique {x : (atN B n).obj m} {y z : (atN Y n).obj m}
    (hy : F.Assigned x y) (hz : F.Assigned x z) : y = z := by
  rcases hy with ⟨a,ha,rfl⟩ | ⟨i,hi,p,hp,b,hb,rfl⟩ <;>
    rcases hz with ⟨c,hc,rfl⟩ | ⟨j,hj,q,hq,d,hd,rfl⟩
  · have e := (mono_iff_injective ((f.app _).app m)).mp
      (inferInstance) (ha.trans hc.symm)
    rw [e]
  · exact (F.overlap hj q d a (hd.trans ha.symm) hf).symm
  · exact F.overlap hi p b c (hb.trans hc.symm) hf
  · exact F.epi_unique hi hj p q b d (hb.trans hd.symm)

include hf in
def prescribed : (latch f n).toSSet ⟶ atN Y n where
  app _ := ↾fun x => (F.assigned x).choose
  naturality := by
    intro m l t
    ext x
    apply F.unique hf (F.assigned _).choose_spec
    have h := (F.assigned x).choose_spec
    change F.Assigned ((atN B n).map t x.val) ((atN Y n).map t (F.assigned x).choose)
    generalize (F.assigned x).choose = w at h ⊢
    generalize x.val = z at h ⊢
    rcases h with ⟨a,rfl,rfl⟩ | ⟨i,hi,p,hp,b,rfl,rfl⟩
    · exact Or.inl ⟨_,NatTrans.naturality_apply (f.app _) t a,
        NatTrans.naturality_apply (q.app _) t a⟩
    · refine Or.inr ⟨i,hi,p,hp,_,NatTrans.naturality_apply (B.map p.op) t b,?_⟩
      rw [NatTrans.naturality_apply,NatTrans.naturality_apply]

include hf in
lemma along (hi : i < n) (a : ⦋i⦌ ⟶ ⦋n⦌) :
    F.prescribed hf ≫ Y.map a.op = (latch f n).ι ≫ B.map a.op ≫ F.val i hi := by
  ext m x
  let y := (F.assigned x).choose
  have h : F.Assigned x.val y := (F.assigned x).choose_spec
  change (Y.map a.op).app m y = (F.val i hi).app m ((B.map a.op).app m x.val)
  generalize x.val = z at h ⊢
  rcases h with ⟨b,rfl,e⟩|⟨j,hj,p,_,b,rfl,e⟩
  · rw [← e,← ConcreteCategory.comp_apply,← NatTrans.comp_app,← q.naturality]
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality a.op) m) b
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply] at e'
    rw [← e']
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.fac i hi) m)
      ((A.map a.op).app m b)).symm
  · rw [← e,← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Y.map_comp,← op_comp]
    have t := (F.nat_apply hi hj (a ≫ p) b).symm
    rw [op_comp,B.map_comp,NatTrans.comp_app,ConcreteCategory.comp_apply] at t
    exact t

include hf in
lemma extension_eq (g : atN B n ⟶ atN Y n) (hg : (latch f n).ι ≫ g = F.prescribed hf) :
    (f.app _ ≫ g = q.app _) ∧
    ∀ j (hj : j < n) (a : ⦋n⦌ ⟶ ⦋j⦌) [Epi a],
      B.map a.op ≫ g = F.val j hj ≫ Y.map a.op := by
  have aux (m : SimplexCategoryᵒᵖ) (x : (latch f n).toSSet.obj m) (y)
      (hy : F.Assigned x.val y) : g.app m x.val = y :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) x).trans
      (F.unique hf (F.assigned x).choose_spec hy)
  constructor
  · ext m x
    exact aux m ⟨_,Or.inl ⟨x,rfl⟩⟩ _ (Or.inl ⟨x,rfl,rfl⟩)
  · intro j hj a ha
    ext m x
    exact aux m ⟨_,Or.inr ⟨j,hj,a,ha,x,rfl⟩⟩ _ (Or.inr ⟨j,hj,a,ha,x,rfl,rfl⟩)

variable {r t : SimplexCategory}

def thru (a : r ⟶ ⦋n⦌) (h : ¬ Epi a) : atN B n ⟶ Y.obj (op r) :=
  B.map (image.ι a).op ≫ F.val _ (img_lt a h) ≫ Y.map (factorThruImage a).op

lemma thru_eq (a : r ⟶ ⦋n⦌) (h : ¬ Epi a) (hi : i < n) (b : ⦋i⦌ ⟶ ⦋n⦌) [Mono b]
    (c : r ⟶ ⦋i⦌) (w : c ≫ b = a) :
    F.thru a h = B.map b.op ≫ F.val i hi ≫ Y.map c.op := by
  let M : MonoFactorisation a := ⟨_,b,c,w⟩
  have hm : image.lift M ≫ b = image.ι a := image.lift_fac M
  have he : factorThruImage a ≫ image.lift M = c := image.fac_lift M
  unfold thru
  rw [← hm,op_comp,B.map_comp,Category.assoc,← Category.assoc (B.map (image.lift M).op),
    F.nat _ hi (image.lift M),Category.assoc,← Y.map_comp,← op_comp,he]

lemma thru_pre (a : r ⟶ ⦋n⦌) (h : ¬ Epi a) (k : t ⟶ r) (hk : ¬ Epi (k ≫ a)) :
    F.thru (k ≫ a) hk = F.thru a h ≫ Y.map k.op := by
  rw [F.thru_eq _ _ (img_lt a h) (image.ι a) (k ≫ factorThruImage a)
      (by rw [Category.assoc,image.fac]),op_comp,Y.map_comp,thru,Category.assoc,Category.assoc]
  rfl

def edge (x : stdSimplex.obj r ⟶ (∂Δ[n] : SSet.{u})) : r ⟶ ⦋n⦌ :=
  stdSimplex.objEquiv (SSet.yonedaEquiv (x ≫ (∂Δ[n]).ι))

lemma proper (x : stdSimplex.obj r ⟶ (∂Δ[n] : SSet.{u})) : ¬ Epi (edge x) := by
  rw [SimplexCategory.epi_iff_surjective]
  exact (SSet.yonedaEquiv x).property

lemma edge_pre (x : stdSimplex.obj r ⟶ (∂Δ[n] : SSet.{u})) (k : t ⟶ r) :
    edge (stdSimplex.map k ≫ x) = k ≫ edge x := by
  unfold edge
  rw [Category.assoc,← SSet.yonedaEquiv_naturality]
  rfl

lemma std_edge (x : stdSimplex.obj r ⟶ (∂Δ[n] : SSet.{u})) :
    stdSimplex.map (edge x) = x ≫ (∂Δ[n]).ι := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  change 𝟙 _ ≫ edge x = edge x
  rw [Category.id_comp]

lemma edge_surj (hi : i < n) (a : ⦋i⦌ ⟶ ⦋n⦌) :
    ∃ x : Δ[i] ⟶ (∂Δ[n] : SSet.{u}), edge x = a := by
  let v : (∂Δ[n] : SSet.{u}).obj (op ⦋i⦌) := ⟨stdSimplex.objEquiv.symm a,by
    rw [boundary_obj_eq_univ i n hi]; trivial⟩
  refine ⟨SSet.yonedaEquiv.symm v,?_⟩
  rw [edge,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

variable {D : SSet.{u}} {q' : A ⟶ gamma.obj D} (G : Stage f q' n)

def faces : Weighted.Cone (∂Δ[n] : SSet.{u}) D (atN B n) where
  component x := G.thru (edge x) (proper x)
  natural k x := by
    have h : ¬ Epi (k ≫ edge x) := by rw [← edge_pre]; exact proper _
    exact (show G.thru (edge (stdSimplex.map k ≫ x)) (proper _) =
        G.thru (k ≫ edge x) h by congr 1; exact edge_pre x k).trans
      (G.thru_pre _ (proper x) _ h)

open Weighted

variable [D.Quasicategory]

lemma compareFaces {U V : SSet.{u}} (i : U ⟶ V)
    (s : U ⟶ maps Δ[n] D) (t : Weighted.Cone (∂Δ[n] : SSet.{u}) D V)
    (h : ∀ {r : SimplexCategory} (x : stdSimplex.obj r ⟶ (∂Δ[n] : SSet.{u})),
      s ≫ restrictAlong D (stdSimplex.map (edge x)) = i ≫ t.component x) :
    s ≫ restrictAlong D (∂Δ[n]).ι = i ≫ assemble t := by
  apply Weighted.equiv.injective
  apply Weighted.Cone.ext
  funext m x
  change (s ≫ restrictAlong D (∂Δ[n]).ι) ≫ restrictAlong D x =
    (i ≫ assemble t) ≫ restrictAlong D x
  rw [Category.assoc,Category.assoc,assemble_fac,← restrict_comp,← std_edge,h x]
  rfl

include hf in
lemma proper_along (a : r ⟶ ⦋n⦌) (h : ¬ Epi a) :
    F.prescribed hf ≫ Y.map a.op = (latch f n).ι ≫ F.thru a h := by
  have e := F.along hf (img_lt _ h) (image.ι a)
  have v := congrArg (fun g => g ≫ Y.map (factorThruImage a).op) e
  rw [Category.assoc,← Y.map_comp,← op_comp,image.fac] at v
  unfold thru
  simp only [Category.assoc] at v
  exact v

include hf in
lemma matches_on_latch : G.prescribed hf ≫ restrictAlong D (∂Δ[n]).ι =
    (latch f n).ι ≫ assemble G.faces := by
  exact compareFaces _ (G.prescribed hf) G.faces (fun x => G.proper_along hf (edge x) (proper x))

lemma extendsFaces {U V : SSet.{u}} (i : U ⟶ V) (hi : anodyneExtensions i)
    (s : U ⟶ maps Δ[n] D) (t : V ⟶ maps (∂Δ[n] : SSet.{u}) D)
    (h : s ≫ restrictAlong D (∂Δ[n]).ι = i ≫ t) :
    ∃ g : V ⟶ maps Δ[n] D, i ≫ g = s ∧ g ≫ restrictAlong D (∂Δ[n]).ι = t := by
  have := hi (restrictAlong D (∂Δ[n]).ι)
    ((HomotopicalAlgebra.fibration_iff _).mp (Reedy.subcomplex _))
  have sq : CommSq s i (restrictAlong D (∂Δ[n]).ι) t := ⟨h⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

lemma fill (h : anodyneExtensions (f.app (op ⦋n⦌))) :
    ∃ g : atN B n ⟶ atN (gamma.obj D) n,
      (f.app _ ≫ g = q'.app _) ∧
      (∀ j (hj : j < n) (a : ⦋n⦌ ⟶ ⦋j⦌) [Epi a],
        B.map a.op ≫ g = G.val j hj ≫ (gamma.obj D).map a.op) ∧
      (∀ i (hi : i < n) (a : ⦋i⦌ ⟶ ⦋n⦌) [Mono a],
        B.map a.op ≫ G.val i hi = g ≫ (gamma.obj D).map a.op) := by
  have hf : Mono (f.app (op ⦋n⦌)) := MotMappingColimits.anodyneMono _ h
  obtain ⟨g,v,w⟩ := extendsFaces (n := n) _ (latch_anodyne h)
    (G.prescribed hf) (assemble G.faces) (G.matches_on_latch hf)
  obtain ⟨e,hg⟩ := G.extension_eq hf g v
  refine ⟨g,e,hg,?_⟩
  intro i hi a ha
  obtain ⟨x,hx⟩ := edge_surj.{u} hi a
  have t := congrArg (fun g => g ≫ restrictAlong D x) w
  change (g ≫ restrictAlong D (∂Δ[n]).ι) ≫ restrictAlong D x =
    assemble G.faces ≫ restrictAlong D x at t
  rw [Category.assoc,← restrict_comp,← std_edge,hx,assemble_fac] at t
  change g ≫ (gamma.obj D).map a.op = G.thru (edge x) (proper x) at t
  rw [G.thru_eq _ _ hi a (𝟙 _) (by rw [Category.id_comp,hx]),op_id,CategoryTheory.Functor.map_id,
    Category.comp_id] at t
  exact t.symm

def add (g : atN B n ⟶ atN Y n) (i : ℕ) (h : i < n+1) : atN B i ⟶ atN Y i :=
  if p : i < n then F.val i p else (show n = i by omega) ▸ g

lemma add_old (g : atN B n ⟶ atN Y n) (h : i < n) :
    F.add g i (by omega) = F.val i h := dite_eq_left h

lemma add_new (g : atN B n ⟶ atN Y n) : F.add g n (by omega) = g := dite_eq_right (lt_irrefl _)

lemma add_nat (g : atN B n ⟶ atN Y n)
    (ep : ∀ j (hj : j < n) (a : ⦋n⦌ ⟶ ⦋j⦌) [Epi a],
      B.map a.op ≫ g = F.val j hj ≫ Y.map a.op)
    (mo : ∀ i (hi : i < n) (a : ⦋i⦌ ⟶ ⦋n⦌) [Mono a],
      B.map a.op ≫ F.val i hi = g ≫ Y.map a.op)
    (hi : i < n+1) (hj : j < n+1) (a : ⦋i⦌ ⟶ ⦋j⦌) :
    B.map a.op ≫ F.add g i hi = F.add g j hj ≫ Y.map a.op := by
  have ep' {r t : ℕ} (hr : r < n+1) (ht : t < n+1) (b : ⦋r⦌ ⟶ ⦋t⦌) [Epi b] :
      B.map b.op ≫ F.add g r hr = F.add g t ht ≫ Y.map b.op := by
    have ht' := SimplexCategory.le_of_epi b
    by_cases h : r < n
    · rw [F.add_old _ h,F.add_old _ (ht'.trans_lt h),F.nat]
    have hn : r = n := by omega
    subst r
    rw [F.add_new]
    by_cases k : t < n
    · rw [F.add_old _ k]; exact ep t k b
    have he : t = n := by omega
    subst t
    rw [F.add_new,SimplexCategory.eq_id_of_epi b]
    simp
  have mo' {r t : ℕ} (hr : r < n+1) (ht : t < n+1) (b : ⦋r⦌ ⟶ ⦋t⦌) [Mono b] :
      B.map b.op ≫ F.add g r hr = F.add g t ht ≫ Y.map b.op := by
    have hr' := SimplexCategory.le_of_mono b
    by_cases h : t < n
    · rw [F.add_old _ h,F.add_old _ (hr'.trans_lt h),F.nat]
    have hn : t = n := by omega
    subst t
    rw [F.add_new]
    by_cases k : r < n
    · rw [F.add_old _ k]; exact mo r k b
    have he : r = n := by omega
    subst r
    rw [F.add_new,SimplexCategory.eq_id_of_mono b]
    simp
  have hm : (image a).len < n+1 := (SimplexCategory.len_le_of_mono (image.ι a)).trans_lt hj
  rw [← image.fac a,op_comp,B.map_comp,Y.map_comp,Category.assoc,ep' hi hm,
    ← Category.assoc,mo' hm hj,Category.assoc]

lemma step (h : anodyneExtensions (f.app (op ⦋n⦌))) :
    ∃ R : Stage f q' (n+1), ∀ i (hi : i < n), R.val i (by omega) = G.val i hi := by
  obtain ⟨g,e,ep,mo⟩ := G.fill h
  have hf' (i : ℕ) (hi : i < n+1) : f.app _ ≫ G.add g i hi = q'.app _ := by
    by_cases he : i < n
    · rw [G.add_old g he,G.fac]
    have : i = n := by omega
    subst i
    rw [G.add_new,e]
  exact ⟨⟨G.add g,hf',fun hi hj a => G.add_nat g ep mo hi hj a⟩,
    fun i hi => G.add_old _ hi⟩

end Stage

variable {D : SSet.{u}} [D.Quasicategory]

/-- Reedy induction against the subcomplex restriction fibrations of Γ. -/
theorem lift (A B : Diagram.{u}) (f : A ⟶ B) (hf : ∀ j, anodyneExtensions (f.app j))
    (q : A ⟶ gamma.obj D) : ∃ h : B ⟶ gamma.obj D, f ≫ h = q := by
  let s : ∀ n, Stage f q n :=
    Nat.rec (motive := Stage f q)
      ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h),
        fun h _ _ => False.elim (Nat.not_lt_zero _ h)⟩
      (fun _ p => (p.step (hf _)).choose)
  have old (i : ℕ) {n : ℕ} (hi : i < n) : (s n).val i hi = (s (i+1)).val i (by omega) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : i < n
      · exact (((s n).step (hf _)).choose_spec i h).trans (ih h)
      · have : n = i := by omega
        subst i
        rfl
  let h : B ⟶ gamma.obj D :=
    { app j := (s (j.unop.len+1)).val j.unop.len (by omega)
      naturality := by
        intro j i a
        let n := i.unop.len + j.unop.len + 1
        have t := (s n).nat (i := i.unop.len) (j := j.unop.len)
          (by dsimp [n]; omega) (by dsimp [n]; omega) a.unop
        rw [old _ (n := n),old _ (n := n)] at t
        exact t }
  exact ⟨h, NatTrans.ext (funext fun j =>
    (s (j.unop.len+1)).fac j.unop.len (by omega))⟩

end GeoVolumeTwo.MotSegalFullyFaithful.Injective

namespace GeoVolumeTwo.MotSegalFullyFaithful
open Mot MotCategoriesComparison MotSegalFlagResolution

/-- The simplicial set of strict transformations is Kan because tensoring
a horn inclusion with the source diagram is objectwise anodyne. -/
theorem strictKan
    {C D : SSet.{u}} {R : Resolution (gamma.obj C)}
    {x y : Vertex simplicialSpaces.{u}}
    {i : up.obj (transformations C D) ⟶ mappingSpace x y}
    (rep : Representation C D R x y i)
    (lift : ∀ (A B : Diagram.{u}) (f : A ⟶ B), (∀ j, anodyneExtensions (f.app j)) →
      ∀ q : A ⟶ gamma.obj D, ∃ h : B ⟶ gamma.obj D, f ≫ h = q) :
    (up.obj (transformations C D)).KanComplex := by
  suffices h : (transformations C D).KanComplex from MotMappingEnriched.liftKan _
  apply MotMappingCore.kanOfExtensions
  intro T U f hf p
  obtain ⟨g, hg⟩ := lift _ _ ((MotSegalFlagResolution.tensor (gamma.obj C)).map f)
    (fun j => hf.whiskerLeft ((gamma.obj C).obj j)) (rep.strict T (up.map p))
  let q := (rep.strict U).symm g
  have hq : up.map f ≫ q = up.map p := by
    apply (rep.strict T).injective
    rw [rep.strNat, show rep.strict U q = g from Equiv.apply_symm_apply _ _, hg]
  have : up.{u}.Full := by
    unfold up SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  have : up.{u}.Faithful := by
    unfold up SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  refine ⟨up.preimage q, up.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, hq]

end GeoVolumeTwo.MotSegalFullyFaithful

namespace GeoVolumeTwo.MotSegalFullyFaithful
open Mot MotCategoriesComparison MotSegalFlagResolution

/-- Relative extension in the flag resolution supplies the weak lifting test
for the comparison of strict transformations with the endpoint mapping space. -/
theorem rectification
    {C D : SSet.{u}} [C.Quasicategory] {R : Resolution (gamma.obj C)}
    {x y : Vertex simplicialSpaces.{u}}
    {i : up.obj (transformations C D) ⟶ mappingSpace x y}
    (rep : Representation C D R x y i)
    (lift : ∀ (A B : Diagram.{u}) (f : A ⟶ B), (∀ j, anodyneExtensions (f.app j)) →
      ∀ q : A ⟶ gamma.obj D, ∃ h : B ⟶ gamma.obj D, f ≫ h = q) :
    Mot.Kan.WeakTest i := by
  intro n a b sq
  obtain ⟨t⟩ := transport n
  let a' := t.bd.hom ≫ a
  let b' := t.simplex.hom ≫ b
  have compat : R.W.map (boundary n).ι ≫ rep.coherent _ b' =
      R.project.app _ ≫ rep.strict _ a' := by
    rw [← rep.cohNat, ← rep.square]
    dsimp only [a', b']
    rw [← Category.assoc, t.inc, Category.assoc, Category.assoc, sq]
  obtain ⟨g, H, hg, h₀, h₁, hside⟩ :=
    MotSegalFlagExtension.extension C R (gamma.obj D) lift n _ _ compat
  let d := (rep.strict _).symm g
  let h := (rep.coherent _).symm H
  have hd : up.map (boundary n).ι ≫ d = a' := by
    apply (rep.strict _).injective
    rw [rep.strNat, show rep.strict _ d = g from Equiv.apply_symm_apply _ _, hg]
  have hstart : up.map SSet.ι₀ ≫ h = d ≫ i := by
    apply (rep.coherent _).injective
    rw [rep.cohNat, rep.square, show rep.coherent _ h = H from Equiv.apply_symm_apply _ _,
      show rep.strict _ d = g from Equiv.apply_symm_apply _ _, h₀]
  have hstop : up.map SSet.ι₁ ≫ h = b' := by
    apply (rep.coherent _).injective
    rw [rep.cohNat, show rep.coherent _ h = H from Equiv.apply_symm_apply _ _, h₁]
  have hwall : up.map ((boundary n).ι ▷ Δ[1]) ≫ h = up.map (fst _ _) ≫ a' ≫ i := by
    apply (rep.coherent _).injective
    rw [rep.cohNat, rep.cohNat, rep.square,
      show rep.coherent _ h = H from Equiv.apply_symm_apply _ _, hside]
  refine ⟨t.simplex.inv ≫ d, t.prism.inv ≫ h, ?_, ?_, ?_, ?_⟩
  · rw [← cancel_epi t.bd.hom, ← Category.assoc, ← t.inc, Category.assoc,
      Iso.hom_inv_id_assoc, hd]
  · rw [← cancel_epi t.simplex.hom, ← Category.assoc, ← t.start, Category.assoc,
      Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_assoc, hstart]
  · rw [← cancel_epi t.simplex.hom, ← Category.assoc, ← t.stop, Category.assoc,
      Iso.hom_inv_id_assoc, hstop]
  · rw [← cancel_epi t.wall.hom, ← Category.assoc, ← t.side, Category.assoc,
      Iso.hom_inv_id_assoc, hwall, ← Category.assoc t.wall.hom, ← t.projBd,
      Category.assoc, Category.assoc]

end GeoVolumeTwo.MotSegalFullyFaithful

namespace GeoVolumeTwo.MotSegalFullyFaithful
open Mot MotCategoriesComparison MotSegalFlagResolution Strict

private lemma heterogeneous_apply {A B A' B' : Type u} {f : A → B} {g : A' → B'}
    {x : A} {y : A'} (p : HEq f g) (q : HEq x y) (r : B = B') : HEq (f x) (g y) := by
  have h := type_eq_of_heq q
  subst A' B'
  rw [eq_of_heq p, eq_of_heq q]

open MotMappingEnriched (lastLower last_spec)

def pullVertex {C : SSet.{u}} {n m : SimplexCategory} (q : simplexIndex.{u}.op.obj (op n))
    {a b : Index n} {s : Flag n m} (h : Admissible a b s)
    (z : ((gamma.obj C).obj ((indices q).obj a)).obj (op m)) :
    ((gamma.obj C).obj ((indices q).obj b)).obj (op m) :=
  ((gamma.obj C).map ((indices q).map (homOfLE ((h.2 0).2.2 (h.2 0).1).2))).app _ z

def strictAction {C D T : SSet.{u}} (d : up.obj T ⟶ up.obj (transformations C D))
    {n m : SimplexCategory} (q : simplexIndex.{u}.op.obj (op n))
    (p : n ⟶ ⦋1⦌) (t : T.obj (op n)) {a b : Index n} {s : Flag n m}
    (h : Admissible a b s) (e : p.toOrderHom a = 0)
    (z : ((gamma.obj C).obj ((indices q).obj a)).obj (op m)) :
    ((gamma.obj D).obj ((indices q).obj b)).obj (op m) :=
  (((d.app _ ⟨T.map (lastLower p h e).op t⟩).down).app ((indices q).obj b)).app _
    (pullVertex (C := C) q h z, stdSimplex.objEquiv.symm (𝟙 m))

lemma project_action
    {C D T : SSet.{u}} {R : Resolution (gamma.obj C)}
    {x y : Vertex simplicialSpaces.{u}}
    {i : up.obj (transformations C D) ⟶ mappingSpace x y}
    (rep : Representation C D R x y i)
    (d : up.obj T ⟶ up.obj (transformations C D))
    {n m : SimplexCategory} (q : simplexIndex.{u}.op.obj (op n))
    (p : n ⟶ ⦋1⦌) (t : T.obj (op n)) {a b : Index n} {s : Flag n m}
    (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (z : ((gamma.obj C).obj ((indices q).obj a)).obj (op m)) :
    ((rep.coherent T (d ≫ i)).app _).app _ (R.gen ⟨n,indices q,p,t,a,b,s,h,e,v,z,𝟙 _⟩) =
    strictAction d q p t h e z := by
  let r : Raw (gamma.obj C) T ((indices q).obj b) m :=
    ⟨n,indices q,p,t,a,b,s,h,e,v,z,𝟙 _⟩
  rw [rep.square]
  change ((rep.strict T d).app _).app _ (((R.project.app T).app _).app _ (R.gen r)) = _
  have eq := R.formula r (lastLower p h e) (last_spec p h e)
  simp only [r, Raw.arrow, Category.comp_id] at eq
  rw [eq]
  exact rep.eval _ _ _ _ _

theorem comparison_of_action
    {C D T : SSet.{u}} {R : Resolution (gamma.obj C)}
    {x y : Vertex simplicialSpaces.{u}}
    {i : up.obj (transformations C D) ⟶ mappingSpace x y}
    (rep : Representation C D R x y i)
    (f : up.obj T ⟶ mappingSpace x y)
    (d : up.obj T ⟶ up.obj (transformations C D))
    (cross : ∀ {n m : SimplexCategory} (q : simplexIndex.{u}.op.obj (op n))
       (p : n ⟶ ⦋1⦌) (t : T.obj (op n)) {a b : Index n} {s : Flag n m}
       (h : Admissible a b s) (e : p.toOrderHom a = 0) (_ : p.toOrderHom b = 1),
       HEq (run (((readPanel f).app _ (q,stdSimplex.objEquiv.symm p,⟨t⟩)).act a b m s h))
           (strictAction d q p t h e)) :
    f = d ≫ i := by
  apply (rep.coherent T).injective
  apply Represent.onGenerators R
  intro n m q p t a b s h e v z
  obtain ⟨w, hw, wf⟩ := rep.action f q p t h e v z
  have he := heterogeneous_apply (cross q p t h e v) hw (type_eq_of_heq wf)
  exact (eq_of_heq (wf.symm.trans he)).trans (project_action rep d q p t h e v z).symm

section
variable {A C D : SSet.{u}} {m : SimplexCategory}

variable [C.Quasicategory] [D.Quasicategory]

lemma strictAction_extension {n : SimplexCategory} (q : simplexIndex.{u}.op.obj (op n))
    (p : n ⟶ ⦋1⦌) (t : (maps C D).obj (op n)) {a b : Index n} {s : Flag n m}
    (h : Admissible a b s) (e : p.toOrderHom a = 0) :
    strictAction (up.map (extensionMap C D)) q p t h e =
      run (Coherent.action (Coherent.arrow (indices q) h)
        (Coherent.read ((maps C D).map (lastLower p h e).op t))
        ((coreFamily_iff _).mp ((maps C D).map (lastLower p h e).op t).property)) := by
  funext z
  apply Coherent.read_inj
  let t' := (maps C D).map (lastLower p h e).op t
  let a' := Coherent.arrow.{u} (indices q) h
  refine (read_extended (C := C) (D := D) (A := stdSimplex.obj ((indices q).obj b).unop)
    ((Weighted.restrictAlong C a').app _ z) t').trans ?_
  refine Eq.trans ?_ (Coherent.read_run (C := C) (D := D) (m := m) a'
    (Coherent.read t') ((coreFamily_iff _).mp t'.property) z).symm
  exact congrArg (fun F => CartesianMonoidalCategory.lift (fst _ _) F ≫ Coherent.read t')
    (Coherent.read_pre (m := m) (C := C) a' z)

theorem comparison_of_extension
    {R : Resolution (gamma.obj C)}
    {x y : Vertex simplicialSpaces.{u}}
    {i : up.obj (transformations C D) ⟶ mappingSpace x y}
    (rep : Representation C D R x y i)
    (f : up.obj (maps C D) ⟶ mappingSpace x y)
    (cross : ∀ {n m : SimplexCategory} (q : simplexIndex.{u}.op.obj (op n))
       (p : n ⟶ ⦋1⦌) (t : (maps C D).obj (op n)) {a b : Index n} {s : Flag n m}
       (h : Admissible a b s) (e : p.toOrderHom a = 0) (_ : p.toOrderHom b = 1),
       HEq (run (((readPanel f).app _ (q,stdSimplex.objEquiv.symm p,⟨t⟩)).act a b m s h))
           (run (Coherent.action (Coherent.arrow (indices q) h)
             (Coherent.read ((maps C D).map (lastLower p h e).op t))
             ((coreFamily_iff _).mp ((maps C D).map (lastLower p h e).op t).property)))) :
    f = up.map (extensionMap C D) ≫ i := by
  apply comparison_of_action rep
  intro n m q p t a b s h e v
  rw [strictAction_extension]
  exact cross q p t h e v

end

end GeoVolumeTwo.MotSegalFullyFaithful

namespace GeoVolumeTwo.MotSegalFullyFaithful
open Mot MotCategoriesComparison MotSegalFlagResolution Strict

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

private lemma action_congr {A B X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {m : SimplexCategory} (i : B ⟶ A) (f : Family m X Y) (g : Family m C D)
    (h : CoreFamily f) (k : CoreFamily g) (e : X = C) (v : Y = D) (w : HEq f g) :
    HEq (run (Coherent.action i f h)) (run (Coherent.action i g k)) := by
  subst X Y
  obtain rfl := eq_of_heq w
  rfl

/-- Applying the nerve to a family of functors computes the extension of
that family to all diagram levels, including the mixed flags. -/
theorem comparison_square {R : Resolution (gamma.obj C)}
    {i : up.obj (transformations C D) ⟶
      mappingSpace (Coherent.nerveMap.app _ (Coherent.point C)) (Coherent.nerveMap.app _ (Coherent.point D))}
    (rep : Representation C D R _ _ i) :
    Source.into C D ≫ Hom.post Coherent.nerveMap (Coherent.point C) (Coherent.point D) =
      up.map (extensionMap C D) ≫ i := by
  apply comparison_of_extension rep
  intro n m q p t a b s h e v
  have eq : readPanel (Source.into C D ≫
        Hom.post Coherent.nerveMap (Coherent.point C) (Coherent.point D)) =
      (simplexIndex.op ◁ (Source.cat C D).strip (Source.standard (maps C D))) ≫
        Coherent.evaluation := by
    change uncurry (Hom.panel _) = _
    erw [Hom.post_panel,Source.into_panel,Coherent.nerveMap,uncurry_natural_left,uncurry_curry]
    rfl
  rw [eq]
  let M := Source.cat C D
  let F := Source.standard (maps C D)
  let L := M.cell F p ⟨t⟩
  have : (L.ob a).val.Quasicategory := (L.ob a).property
  have : (L.ob b).val.Quasicategory := (L.ob b).property
  exact action_congr (Coherent.arrow (indices q) h) (L.act _ _ _ _ h) _
    (L.inv _ _ _ _ h rfl) _
    (show (M.side (p.toOrderHom a)).val = C by rw [e]; rfl)
    (show (M.side (p.toOrderHom b)).val = D by rw [v]; rfl)
    (M.cross (MotMappingEnriched.ordered p h) (F.val p ⟨t⟩ h) e v)

lemma isGamma_point (A : SSet.{u}) [A.Quasicategory] :
    IsGamma A (Coherent.nerveMap.app _ (Coherent.point A)) := by
  rw [Coherent.point_map]
  exact ⟨fun i => MotCategoriesQuasi.coreKan
    (C := Mapping (stdSimplex.obj i.unop) A),rfl⟩

theorem weak_post_of_comparison {R : Resolution (gamma.obj C)}
    {i : up.obj (transformations C D) ⟶
      mappingSpace (Coherent.nerveMap.app _ (Coherent.point C)) (Coherent.nerveMap.app _ (Coherent.point D))}
    (rep : Representation C D R _ _ i)
    (hs : (up.obj (transformations C D)).KanComplex)
    (he : Mot.WeakEquivalence (up.map (extensionMap C D))) (ht : Mot.Kan.WeakTest i) :
    Mot.WeakEquivalence (Hom.post Coherent.nerveMap (Coherent.point C) (Coherent.point D)) := by
  have : (maps C D).KanComplex := MotCategoriesQuasi.coreKan
  have := MotMappingEnriched.liftKan (maps C D)
  have := (Hom.kan (Coherent.point C) (Coherent.point D)).1
  have := (Hom.kan (Coherent.point C) (Coherent.point D)).2
  apply Param.cancel_pre _ _ (Source.weak C D)
  rw [comparison_square rep]
  exact ((MotKan.weakIso _).mp he).comp ((MotKan.weakIso _).mp
    (MotMappingEnriched.weak_of_boundary _ ht))

theorem sufficient
    (h : ∀ (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory],
      Mot.WeakEquivalence (Hom.post Coherent.nerveMap (Coherent.point A) (Coherent.point B))) :
    Mot.SegalFullyFaithful.Expected.fullyFaithful.{u} := by
  refine ⟨Coherent.nerveMap,?_,?_⟩
  · intro x
    rw [Coherent.vertex]
    exact ⟨fun i => by
      have : (underlying x).Quasicategory := (x.ob 0).property
      exact MotCategoriesQuasi.coreKan (C := Mapping (stdSimplex.obj i.unop) (underlying x)), rfl⟩
  intro x y
  refine ⟨Hom.post Coherent.nerveMap x y,?_,?_⟩
  · rw [Coherent.flat x, Coherent.flat y]
    exact @h _ _ (x.ob 0).property (y.ob 0).property
  · have w := Hom.post_panel Coherent.nerveMap (𝟙 (mappingSpace x y))
    rw [Category.id_comp,Hom.panel,Hom.panel,Category.id_comp] at w
    exact w

/-- The coherent nerve realizes Γ on vertices and induces weak equivalences
on all endpoint mapping spaces. -/
theorem fullyFaithful : Mot.SegalFullyFaithful.Expected.fullyFaithful.{u} := by
  apply sufficient
  intro A B hA hB
  obtain ⟨R⟩ := MotSegalFlagResolution.existsResolution (gamma.obj A)
  obtain ⟨i,⟨rep⟩⟩ := representation A B R _ _ (isGamma_point A) (isGamma_point B)
  have hs := strictKan rep (Injective.lift (D := B))
  exact weak_post_of_comparison rep hs liftedExtension
    (rectification rep (Injective.lift (D := B)))

end GeoVolumeTwo.MotSegalFullyFaithful
