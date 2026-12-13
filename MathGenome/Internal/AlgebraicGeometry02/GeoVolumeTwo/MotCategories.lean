import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesConservative
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategoriesComparison
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategoriesTransfer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategories
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesComparison
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
/-!
# Small ∞-categories in the coherent nerve

At level m we use the core of the functor quasicategory out of Δ[m].
The condition on a parameter edge is pointwise invertibility. In particular
the vertices at level one still range over every arrow.

* The presentability argument uses the comparison, transfer and reflection
  propositions as explicit parameters.
* `Panels` identifies the endpoint fiber by its data on crossing flags.
* `Arrows` characterizes the isomorphisms of the homotopy category.
* `Post` constructs composition triangles and compares them to the tests.
* `Compare` proves compatibility with postcomposition on the small cores,
  so strict conservativity applies to the given edge.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCategories
open Mot Mot.SmallCategories MotMappingCore.Pointwise SSet.HomotopyCategory
variable {C A : SSet.{u}}

namespace Panels
variable {P : SSet.{u} → Prop}

abbrev Obj (P : SSet.{u} → Prop) := {X // P X}
def pt (c : Bool) (X : Obj P) (n : SimplexCategory) : CoherentSimplex P c n where
  ob _ := X
  act _ _ _ _ _ := snd _ _
  inv _ _ _ _ _ _ _ x := goodConstant _ x
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

end Panels

def categoryPoint (C : SSet.{u}) (h : C.Quasicategory) : Vertex Categories.{u} :=
  Panels.pt true (P := Quasicategory) ⟨C,h⟩ ⦋0⦌

theorem objects_conditional : SmallCategories.Expected.objects.{u} :=
  fun C h => ⟨categoryPoint C h,rfl⟩

open MotCategoriesConservative (coreEdge coreKan mapCore)

theorem levelKan (m : ℕ) (x : Vertex Categories.{u}) : (level m (underlying x)).KanComplex := by
  have : (underlying x).Quasicategory := (x.ob 0).property
  exact coreKan

def intoOrdinal (m : ℕ) : Δ[m] ⟶ nerve (ULift.{u} (Fin (m+1))) where
  app n := ↾fun x =>
    OrderHom.toFunctor (show Fin (n.unop.len+1) →o ULift.{u} (Fin (m+1)) from
      ⟨fun j => ⟨(stdSimplex.objEquiv x).toOrderHom j⟩,fun _ _ h =>
        (stdSimplex.objEquiv x).toOrderHom.monotone h⟩)
  naturality := by intros; rfl

def fromOrdinal (m : ℕ) : nerve (ULift.{u} (Fin (m+1))) ⟶ Δ[m] where
  app _ := ↾fun x => stdSimplex.objMk ⟨fun j => (x.obj j).down,fun _ _ h => x.monotone h⟩
  naturality := by intros; rfl

theorem simplexQuasi (m : ℕ) : (Δ[m] : SSet.{u}).Quasicategory where
  hornFilling' n i H hi hl := by
    obtain ⟨f,w⟩ := Quasicategory.hornFilling hi hl (H ≫ intoOrdinal m)
    refine ⟨f ≫ fromOrdinal m,?_⟩
    rw [← Category.assoc,← w,Category.assoc,
      show intoOrdinal m ≫ fromOrdinal.{u} m = 𝟙 _ from by
        ext k x
        apply stdSimplex.objEquiv.injective
        ext j
        rfl,
      Category.comp_id]

def simplexPoint (m : ℕ) : Vertex Categories.{u} := categoryPoint _ (simplexQuasi m)

theorem simplexPoint_val (m : ℕ) : underlying (simplexPoint.{u} m) = Δ[m] := rfl

open MonoidalClosed

/-- A vertex of the core has no restriction beyond being a vertex. -/
def vertexCore (C : SSet.{u}) : Vertex (core C).toSSet ≃ Vertex C where
  toFun x := x.val
  invFun x := ⟨x,by
    intro a
    have : a = SimplexCategory.σ 0 := Subsingleton.elim _ _
    subst a
    exact goodConstant C x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def familyAt {n : ℕ} (x : (Mapping A C) _⦋n⦌) : Family ⦋n⦌ A C :=
  (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm x)

lemma evaluated {n : ℕ} (x : (Mapping A C) _⦋n⦌) (a : ⦋1⦌ ⟶ ⦋n⦌) (j : Vertex A) :
    (MappingCore.evaluate C j).app _ ((Mapping A C).map a.op x) =
      (familyAt x).app _ (stdSimplex.objEquiv.symm a,A.σ 0 j) :=
  MotCategoriesQuasi.evalParam (SSet.yonedaEquiv.symm x) (stdSimplex.objEquiv.symm a) j

lemma coreFamily_iff [C.Quasicategory] {n : ℕ} (x : (Mapping A C) _⦋n⦌) :
    x ∈ (core (Mapping A C)).obj (op ⦋n⦌) ↔ CoreFamily (familyAt x) := by
  constructor
  · intro h a j
    change Good ((familyAt x).app _ (stdSimplex.objEquiv.symm a,A.σ 0 j))
    rw [← evaluated]
    exact good_map _ (h a)
  · intro h a
    apply detect
    intro j
    rw [evaluated]
    exact h a j

/-- At level one this includes every 1-simplex, even when its class
in the homotopy category is not an isomorphism. -/
def levelVertices (m : ℕ) (C : SSet.{u}) : Vertex (level m C) ≃ C _⦋m⦌ :=
  (vertexCore _).trans <| SSet.yonedaEquiv.symm.trans <|
    (show (Δ[0] ⟶ Mapping Δ[m] C) ≃ (Δ[m] ⊗ Δ[0] ⟶ C) from
      ⟨uncurry,curry,curry_uncurry,uncurry_curry⟩).trans <|
      (Iso.homCongr (show Δ[m] ⊗ Δ[0] ≅ Δ[m] from
        (whiskerLeftIso _ (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit)) ≪≫ ρ_ _) (Iso.refl _)).trans
          SSet.yonedaEquiv

section SimplicialSpaces
attribute [local instance] uliftCategory

abbrev simplexIndex := nerve (ULift.{u+1} SimplexCategory)

lemma smallSimplexIndex : Small.{u} simplexIndex.{u}.N := by
  let down : simplexIndex.{u}.N → (nerve SimplexCategory).S :=
    fun x => SSet.S.mk (dim := x.dim) (x.simplex ⋙ CategoryTheory.ULift.downFunctor)
  let up : (nerve SimplexCategory).S → simplexIndex.{u}.S :=
    fun x => SSet.S.mk (dim := x.dim) (x.simplex ⋙ CategoryTheory.ULift.upFunctor)
  refine small_of_injective (f := down) ?_
  intro x y e
  exact (SSet.N.ext_iff x y).mpr (congrArg up e)

abbrev simplicialSpaces := Mot.Yoneda.presheaves simplexIndex.{u}

/-- Localize simplicial spaces at the family given by the comparison, then
transport the resulting presentability to the coherent nerve. -/
theorem presentable_conditional
    (comparison : CategoriesComparison.Expected.comparison.{u})
    (transfer : Transfer.Expected.presentable.{u})
    (reflection : Relations.Expected.reflection.{u+1,u}) :
    SmallCategories.Expected.presentable.{u} := by
  obtain ⟨_,_,_,_,_,h⟩ := MotCompact.presheaf.{u} simplexIndex smallSimplexIndex
  obtain ⟨s,hs⟩ := comparison
  obtain ⟨D,_,i,hD,hi,_⟩ :=
    reflection simplicialSpaces h.1 (Set.range s) (by infer_instance)
  have hq : D.Quasicategory := hD.1.choose_spec.1
  obtain ⟨e,he⟩ := hs D i hi
  exact transfer Categories D MotCategoriesQuasi.quasi hq e he hD

end SimplicialSpaces

/-!
The fiber of the endpoint map consists of prisms with constant ends.
Only crossing flags contribute data. Relabel those flags by simplices of
the Kan core of the functor category to identify the fiber with a mapping
space in Spaces. This uses the cylinder model of Dugger–Spivak §4.3.
-/
namespace Panels
open MotMappingCore MappingCore
variable {P : SSet.{u} → Prop} {c : Bool} {n m l : SimplexCategory}
  {a b d : Index n} {s t r : Flag n m}

lemma eqActs {U V : CoherentSimplex P c n} (e : U.ob = V.ob)
    (h : ∀ i j k t w, HEq (U.act i j k t w) (V.act i j k t w)) : U = V := by
  cases U; cases V
  dsimp only at e h
  subst_vars
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j k t w
  exact eq_of_heq (h i j k t w)

lemma admissible_image' (h : Admissible a b s) (f : l ⟶ m) : Admissible a b (s ∘ f.toOrderHom) :=
  ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩

lemma piece (U : CoherentSimplex P c n) (h : Admissible a b s)
    {k : SimplexCategory} (f : k ⟶ m) (x : (U.ob a).val.obj (op k)) :
    (U.act a b m s h).app _ (stdSimplex.objEquiv.symm f,x) =
      run (U.act a b k (s ∘ f.toOrderHom) (admissible_image' h f)) x := by
  rw [U.natural _ _ _ _ h _ f]
  change _ = (U.act a b m s h).app _ (stdSimplex.objEquiv.symm (𝟙 k ≫ f),x)
  rw [Category.id_comp]

lemma act_id (U : CoherentSimplex P c n) (h : Admissible a a s) :
    U.act _ _ _ _ h = snd _ _ := by
  ext k x
  obtain ⟨f,y⟩ := x
  change (U.act _ _ _ _ h).app _ (stdSimplex.objEquiv.symm (stdSimplex.objEquiv f),y) = _
  rw [piece]
  exact U.unit _ _ _ (admissible_image' h (stdSimplex.objEquiv f)) (LongHom.singletonFlag (admissible_image' h _)) _

lemma vertex (x : Vertex (coherentNerve P c)) : x = pt c (x.ob 0) ⦋0⦌ := by
  apply eqActs
  · funext i
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
    rfl
  intro i j k t w
  have e : j = i := Subsingleton.elim (α := Fin 1) _ _
  subst j
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact heq_of_eq (act_id x w)

lemma composition (U : CoherentSimplex P c n) (h : Admissible a b s)
    (g : Admissible b d t) (w : Admissible a d r) (e : ∀ i, r i = s i ∪ t i) :
    U.act _ _ _ _ w = CartesianMonoidalCategory.lift (fst _ _) (U.act _ _ _ _ h) ≫ U.act _ _ _ _ g := by
  ext k x
  obtain ⟨f,y⟩ := x
  let i := stdSimplex.objEquiv f
  change (U.act _ _ _ _ w).app _ (stdSimplex.objEquiv.symm i,y) =
    (U.act _ _ _ _ g).app _ (stdSimplex.objEquiv.symm i,
      (U.act _ _ _ _ h).app _ (stdSimplex.objEquiv.symm i,y))
  rw [piece,piece,piece]
  exact U.comp _ _ _ _ _ _ _ _ _ _ (fun _ => e _) _

variable {T : SSet.{u+1}} {X Y : Obj P}
def side (X Y : Obj P) : Fin 2 → Obj P
  | 0 => X
  | 1 => Y

structure Panel (c : Bool) (X Y : Obj P) (T : SSet.{u+1}) where
  H : Δ[1] ⊗ T ⟶ coherentNerve P c
  edge : ∀ i : Fin 2, atEnd i _ ≫ H = SSet.const (pt c (side X Y i) ⦋0⦌)

variable (G : Panel c X Y T) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))

def tile : CoherentSimplex P c n := G.H.app _ (stdSimplex.objEquiv.symm p,z)

lemma nat (f : l ⟶ n) :
    tile G (f ≫ p) (T.map f.op z) = CoherentSimplex.restrict f (tile G p z) :=
  by
    let x : (Δ[1] ⊗ T).obj (op n) := (stdSimplex.objEquiv.symm p,z)
    exact NatTrans.naturality_apply G.H f.op x

lemma const_tile (i : Fin 2) : tile G (n.const ⦋1⦌ i) z = pt c (side X Y i) n :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (G.edge i) (op n)) z

lemma obj_eq (i : Index n) : (tile G p z).ob i = side X Y (p.toOrderHom i) := by
  have w := nat G p z (⦋0⦌.const n i)
  rw [show ⦋0⦌.const n i ≫ p = ⦋0⦌.const ⦋1⦌ (p.toOrderHom i) from rfl,const_tile] at w
  exact congrArg (fun E => E.ob 0) w.symm

lemma act_eq {U V : CoherentSimplex P c n} {i j : Index n} {t : Flag n m}
    (h : Admissible a b s) (g : Admissible i j t)
    (eq : U = V) (ea : a = i) (eb : b = j) (es : s = t) :
    HEq (U.act _ _ _ _ h) (V.act _ _ _ _ g) := by subst_vars; rfl

lemma same (h : Admissible a b s) (e : p.toOrderHom a = p.toOrderHom b) :
    HEq ((tile G p z).act _ _ _ _ h) (snd (stdSimplex.obj m) (side X Y (p.toOrderHom a)).val) := by
  obtain ⟨f,u,k⟩ := LongHom.retractFlag h
  have w := nat G p z f
  have v : f ≫ p = n.const ⦋1⦌ (p.toOrderHom a) := by
    ext i : 3
    obtain ⟨j,hj⟩ := k i
    exact le_antisymm ((p.toOrderHom.monotone ((h.2 j).2.2 hj).2).trans_eq e.symm)
      (p.toOrderHom.monotone ((h.2 j).2.2 hj).1)
  rw [v,const_tile] at w
  have w' := act_eq h h w.symm rfl rfl rfl
  exact (act_eq (U := tile G p z) (admissible_image f h) h rfl (u 0 _ (h.2 0).1)
    (u 0 _ (h.2 0).2.1) (LongHom.fix_image u)).symm.trans w'

abbrev Label (c : Bool) (X Y : Obj P) (m : SimplexCategory) :=
  {f : Family m X.val Y.val // c = true → CoreFamily f}

def reindex (α : l ⟶ m) (f : Label c X Y m) : Label c X Y l :=
  ⟨(stdSimplex.map α ▷ _) ≫ f.val, fun eq e x => f.property eq (e ≫ α) x⟩

structure Record (c : Bool) (X Y : Obj P) (T : SSet.{u+1}) where
  read : ∀ {n m : SimplexCategory} (p : n ⟶ ⦋1⦌) (_z : T.obj (op n))
    {a b : Index n} {s : Flag n m}, Admissible a b s →
      p.toOrderHom a = 0 → p.toOrderHom b = 1 → Label c X Y m
  horiz : ∀ {n m l} (p : n ⟶ ⦋1⦌) z {a b : Index l} {s : Flag l m}
    (α : l ⟶ n) (h : Admissible a b s) e v,
    read (α ≫ p) (T.map α.op z) h e v = read p z (admissible_image α h) e v
  vert : ∀ {n m l} (p : n ⟶ ⦋1⦌) z {a b : Index n} {s : Flag n m}
    (α : l ⟶ m) (h : Admissible a b s) e v,
    read p z (admissible_image' h α) e v = reindex α (read p z h e v)
  front : ∀ {n m} (p : n ⟶ ⦋1⦌) z {a b d : Index n} {s t r : Flag n m}
    (_h : Admissible a b s) (g : Admissible b d t) (w : Admissible a d r),
    (∀ i, r i = s i ∪ t i) → ∀ e u v, read p z w e v = read p z g u v
  back : ∀ {n m} (p : n ⟶ ⦋1⦌) z {a b d : Index n} {s t r : Flag n m}
    (h : Admissible a b s) (_g : Admissible b d t) (w : Admissible a d r),
    (∀ i, r i = s i ∪ t i) → ∀ e u v, read p z w e v = read p z h e u

def transport {U V : Obj P} (e : U = X) (v : V = Y) (f : Label c U V m) : Label c X Y m :=
  e ▸ v ▸ f

lemma transport_val {U V : Obj P} (e : U = X) (v : V = Y) (f : Label c U V m) :
    HEq (transport e v f).val f.val := by subst_vars; rfl

def read (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    Label c X Y m :=
  transport ((obj_eq G p z a).trans (by rw [e]; rfl))
    ((obj_eq G p z b).trans (by rw [v]; rfl))
    ⟨(tile G p z).act _ _ _ _ h,(tile G p z).inv _ _ _ _ h⟩

lemma read_val (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    HEq (read G p z h e v).val ((tile G p z).act _ _ _ _ h) :=
  transport_val _ _ _

lemma move_pre {U V : Obj P} {f : Family m X.val Y.val} {g : Family m U.val V.val}
    (ex : U = X) (ey : V = Y) (eq : HEq f g) (α : l ⟶ m) :
    HEq ((stdSimplex.map α ▷ _) ≫ f) ((stdSimplex.map α ▷ _) ≫ g) := by
  subst_vars; rfl

lemma remove_left {U V W : Obj P} (f : Family m U.val V.val) (g : Family m V.val W.val)
    (e : U = X) (v : V = X) (eq : HEq f (snd (stdSimplex.obj m) X.val)) :
    HEq (CartesianMonoidalCategory.lift (fst _ _) f ≫ g) g := by
  subst_vars; rfl

lemma remove_right {U V W : Obj P} (f : Family m U.val V.val) (g : Family m V.val W.val)
    (e : V = Y) (v : W = Y) (eq : HEq g (snd (stdSimplex.obj m) Y.val)) :
    HEq (CartesianMonoidalCategory.lift (fst _ _) f ≫ g) f := by
  subst_vars; rfl

def record : Record c X Y T where
  read {_ _} p z {_ _ _} h e v := read G p z h e v
  horiz {_ _ _} p z {_ _ _} α h e v := by
    apply Subtype.ext
    apply eq_of_heq
    exact (read_val G _ _ h e v).trans ((act_eq h h (nat G p z α) rfl rfl rfl).trans
      (read_val G p z (admissible_image α h) e v).symm)
  vert {_ _ _} p z {_ _ _} α h e v := by
    apply Subtype.ext
    apply eq_of_heq
    refine (read_val G _ _ _ e v).trans ?_
    rw [(tile G p z).natural _ _ _ _ h _ α]
    exact (move_pre ((obj_eq G p z _).trans (by rw [e]; rfl))
      ((obj_eq G p z _).trans (by rw [v]; rfl)) (read_val G p z h e v) α).symm
  front {_ _} p z {_ _ _ _ _ _} h g w j e u v := by
    apply Subtype.ext
    apply eq_of_heq
    refine (read_val G p z w e v).trans (HEq.trans ?_ (read_val G p z g u v).symm)
    rw [composition _ h g w j]
    exact remove_left _ _ (obj_eq G p z _) ((obj_eq G p z _).trans (by rw [e,u]))
      (same G p z h (e.trans u.symm))
  back {_ _} p z {_ _ _ _ _ _} h g w j e u v := by
    apply Subtype.ext
    apply eq_of_heq
    refine (read_val G p z w e v).trans (HEq.trans ?_ (read_val G p z h e u).symm)
    rw [composition _ h g w j]
    exact remove_right _ _ (obj_eq G p z _) ((obj_eq G p z _).trans (by rw [u,v]))
      (same G p z g (u.trans v.symm))

abbrev Input (c : Bool) (X Y : Obj P) (i j : Fin 2) (m : SimplexCategory) :=
  i = 0 → j = 1 → Label c X Y m

def entry (i j : Fin 2) (f : Input c X Y i j m) (h : i ≤ j) :
    Label c (side X Y i) (side X Y j) m :=
  match i,j with
  | 0,0 => ⟨snd _ _,fun _ _ x => goodConstant _ x⟩
  | 1,1 => ⟨snd _ _,fun _ _ x => goodConstant _ x⟩
  | 0,1 => f rfl rfl
  | 1,0 => False.elim (by revert h; decide)

lemma entry_id (i : Fin 2) (f : Input c X Y i i m) (h : i ≤ i) :
    (entry i i f h).val = snd _ _ := by fin_cases i <;> rfl

lemma entry_cross {i j : Fin 2} (f : Input c X Y i j m) (h : i ≤ j)
    (e : i = 0) (v : j = 1) : HEq (entry i j f h).val (f e v).val := by
  subst_vars; rfl

lemma entry_pre {i j : Fin 2} (f : Input c X Y i j m) (g : Input c X Y i j l)
    (h : i ≤ j) (α : l ⟶ m) (w : ∀ e v, g e v = reindex α (f e v)) :
    (entry i j g h).val = (stdSimplex.map α ▷ _) ≫ (entry i j f h).val := by
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction | exact congrArg Subtype.val (w rfl rfl)

lemma entry_union {i j k : Fin 2} (f : Input c X Y i j m) (g : Input c X Y j k m)
    (q : Input c X Y i k m) (h : i ≤ j) (w : j ≤ k) (d : i ≤ k)
    (fr : ∀ e u v, q e v = g u v) (bk : ∀ e u v, q e v = f e u) :
    ∀ x, run (entry i k q d).val x =
      run (entry j k g w).val (run (entry i j f h).val x) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try first | contradiction | exact fun _ => rfl
  · exact fun x => congrArg (fun y : Label c X Y m => run y.val x) (fr rfl rfl rfl)
  · exact fun x => congrArg (fun y : Label c X Y m => run y.val x) (bk rfl rfl rfl)

variable (R : Record c X Y T)
def build : CoherentSimplex P c n where
  ob i := side X Y (p.toOrderHom i)
  act _ _ _ _ h := (entry _ _ (R.read p z h) (MotMappingEnriched.ordered p h)).val
  inv _ _ _ _ h := (entry _ _ (R.read p z h) (MotMappingEnriched.ordered p h)).property
  natural _ _ _ _ h _ α _ := entry_pre _ _ _ _ (R.vert p z α h)
  unit i m s h _ x := by rw [entry_id]; rfl
  comp _ _ _ _ _ _ _ h g w j := entry_union _ _ _ _ _ _
    (R.front p z h g w j) (R.back p z h g w j)

lemma build_nat (α : l ⟶ n) :
    build (α ≫ p) (T.map α.op z) R = CoherentSimplex.restrict α (build p z R) := by
  refine eqActs rfl ?_
  intro i j k t h
  apply heq_of_eq
  exact congrArg (fun f => (entry _ _ f (MotMappingEnriched.ordered (α ≫ p) h)).val)
    (show R.read (α ≫ p) (T.map α.op z) h = R.read p z (admissible_image α h)
      from funext fun e => funext fun v => R.horiz p z α h e v)

def panel : Panel c X Y T where
  H := {
    app _ := ↾fun w => build (stdSimplex.objEquiv w.1) w.2 R
    naturality := by
      intro k l α
      ext w
      exact build_nat (stdSimplex.objEquiv w.1) w.2 R α.unop }
  edge i := by
    ext k x
    change build (k.unop.const ⦋1⦌ i) x R = pt c (side X Y i) k.unop
    refine eqActs rfl ?_
    intro a b m s h
    exact heq_of_eq (entry_id i (R.read (k.unop.const ⦋1⦌ i) x h) le_rfl)

lemma panel_ext {G H : Panel c X Y T} (h : G.H = H.H) : G = H := by
  cases G; cases H; cases h; rfl

lemma rec_ext {R S : Record c X Y T} (h : @R.read = @S.read) : R = S := by
  cases R; cases S; cases h; rfl

lemma rec_panel : record (panel R) = R := by
  apply rec_ext
  funext n m p z a b s h e v
  apply Subtype.ext
  apply eq_of_heq
  exact (read_val (panel R) p z h e v).trans
    (entry_cross (R.read p z h) (MotMappingEnriched.ordered p h) e v)

lemma record_inj : Function.Injective (record (P := P) (c := c) (X := X) (Y := Y) (T := T)) := by
  intro G H w
  apply panel_ext
  ext k x
  let p := stdSimplex.objEquiv x.1
  change tile G p x.2 = tile H p x.2
  apply eqActs
  · exact funext fun i => (obj_eq _ _ _ i).trans (obj_eq _ _ _ i).symm
  intro i j m t h
  by_cases eq : p.toOrderHom i = p.toOrderHom j
  · exact (same G p x.2 h eq).trans (same H p x.2 h eq).symm
  have lt := lt_of_le_of_ne (MotMappingEnriched.ordered p h) eq
  obtain ⟨e,v⟩ := (show ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 by decide) _ _ lt
  have l : read G p x.2 h e v = read H p x.2 h e v :=
    congrArg (fun r : Record c X Y T => r.read p x.2 h e v) w
  exact (read_val G p x.2 h e v).symm.trans
    ((heq_of_eq (congrArg Subtype.val l)).trans (read_val H p x.2 h e v))

def encode (c : Bool) (X Y : Obj P) (T : SSet.{u+1}) :
    Panel c X Y T ≃ Record c X Y T :=
  ⟨record,panel,fun _ => record_inj (rec_panel _),rec_panel⟩

def panels (c : Bool) (X Y : Obj P) (T : SSet.{u+1}) :
    (T ⟶ mappingSpace (C := coherentNerve P c) (pt c X ⦋0⦌) (pt c Y ⦋0⦌)) ≃ Panel c X Y T where
  toFun f := {
    H := uncurry (f ≫ forgetEndpoints _ _)
    edge := by
      intro i
      fin_cases i
      · exact (condition f).1
      · exact (condition f).2 }
  invFun G := makePath (toUnit _) G.H ⟨G.edge 0,G.edge 1⟩
  left_inv f := by
    apply over_ext
    · exact SemiCartesianMonoidalCategory.toUnit_unique _ _
    exact curry_uncurry (f ≫ forgetEndpoints _ _)
  right_inv G := panel_ext (uncurry_curry G.H)

variable {P' : SSet.{u} → Prop} {c' : Bool} {X' Y' : Obj P'}

structure Change (c : Bool) (X Y : Obj P) (c' : Bool) (X' Y' : Obj P') where
  e : ∀ m, Label c X Y m ≃ Label c' X' Y' m
  nat : ∀ {m l} (α : l ⟶ m) f, e l (reindex α f) = reindex α (e m f)

variable (E : Change c X Y c' X' Y')
def convertRecord : Record c' X' Y' T where
  read {_ _} p z {_ _ _} h e v := E.e _ (R.read p z h e v)
  horiz {_ _ _} p z {_ _ _} α h e v := congrArg _ (R.horiz p z α h e v)
  vert {_ _ _} p z {_ _ _} α h e v := by rw [R.vert,E.nat]
  front {_ _} p z {_ _ _ _ _ _} h g w j e u v := congrArg _ (R.front p z h g w j e u v)
  back {_ _} p z {_ _ _ _ _ _} h g w j e u v := congrArg _ (R.back p z h g w j e u v)

def Change.symm : Change c' X' Y' c X Y where
  e m := (E.e m).symm
  nat α f := by
    apply (E.e _).injective
    rw [Equiv.apply_symm_apply,E.nat,Equiv.apply_symm_apply]

def changeEquiv (T : SSet.{u+1}) : Record c X Y T ≃ Record c' X' Y' T where
  toFun R := convertRecord R E
  invFun R := convertRecord R E.symm
  left_inv R := by
    apply rec_ext
    funext n m p z a b s h e v
    exact (E.e m).symm_apply_apply _
  right_inv R := by
    apply rec_ext
    funext n m p z a b s h e v
    exact (E.e m).apply_symm_apply _

abbrev fiber (c : Bool) (X Y : Obj P) :=
  mappingSpace (C := coherentNerve P c) (pt c X ⦋0⦌) (pt c Y ⦋0⦌)

def decode (c : Bool) (X Y : Obj P) (T : SSet.{u+1}) :
    (T ⟶ fiber c X Y) ≃ Record c X Y T :=
  (panels c X Y T).trans (encode c X Y T)

lemma decode_pre {U : SSet.{u+1}} (f : U ⟶ T) (g : T ⟶ fiber c X Y)
    (w : U.obj (op n)) (h : Admissible a b s) (e : p.toOrderHom a = 0)
    (v : p.toOrderHom b = 1) :
    (decode c X Y U (f ≫ g)).read p w h e v =
      (decode c X Y T g).read p (f.app _ w) h e v := by
  apply Subtype.ext
  apply eq_of_heq
  refine (read_val (panels c X Y U (f ≫ g)) p w h e v).trans (HEq.trans ?_
    (read_val (panels c X Y T g) p (f.app _ w) h e v).symm)
  apply act_eq h h _ rfl rfl rfl
  change (uncurry ((f ≫ g) ≫ forgetEndpoints _ _)).app _ _ = _
  rw [Category.assoc,uncurry_natural_left]
  rfl

def fiberIso : fiber c X Y ≅ fiber c' X' Y' := by
  let F (T : SSet.{u+1}) := ((decode c X Y T).trans (changeEquiv E T)).trans
    (decode c' X' Y' T).symm
  refine representIso F ?_
  intro T U f g
  apply (decode c' X' Y' U).injective
  have fac {T} (g : T ⟶ fiber c X Y) :
      decode c' X' Y' T (F T g) = convertRecord (decode c X Y T g) E :=
    (decode c' X' Y' T).apply_symm_apply _
  rw [fac]
  apply rec_ext
  funext n m p z a b s h e v
  rw [decode_pre p f (F T g),fac]
  exact congrArg (E.e _) (decode_pre p f g z h e v)

variable (A B : InfinityCategory.{u})
abbrev homCore (A B : InfinityCategory.{u}) := (core (Mapping A.val B.val)).toSSet

def homObj : Space.{u} := by
  have : B.val.Quasicategory := B.property
  exact ⟨homCore A B,coreKan⟩

def one : Space.{u} := ⟨𝟙_ SSet,unitKan⟩

def transposeLabel (f : Label true A B m) : stdSimplex.obj m ⟶ Mapping A.val B.val :=
  curry ((β_ _ _).hom ≫ f.val)

lemma untranspose (f : Label true A B m) :
    (β_ _ _).hom ≫ uncurry (transposeLabel A B f) = f.val := by
  rw [transposeLabel,uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp]

lemma labelGood (f : Label true A B m) :
    SSet.yonedaEquiv (transposeLabel A B f) ∈ (core (Mapping A.val B.val)).obj (op m) := by
  have : B.val.Quasicategory := B.property
  apply (coreFamily_iff _).mpr
  unfold familyAt
  erw [Equiv.symm_apply_apply,untranspose]
  exact f.property rfl

def send (f : Label true A B m) : stdSimplex.obj m ⟶ homCore A B :=
  SSet.yonedaEquiv.symm ⟨_,labelGood A B f⟩

lemma send_ι (f : Label true A B m) :
    send A B f ≫ (core _).ι = transposeLabel A B f := by
  apply SSet.yonedaEquiv.injective
  rw [send,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  rfl

def receive (g : stdSimplex.obj m ⟶ homCore A B) : Label true A B m :=
  ⟨(β_ _ _).hom ≫ uncurry (g ≫ (core _).ι),by
    intro _
    have : B.val.Quasicategory := B.property
    have h := (coreFamily_iff (SSet.yonedaEquiv g).val).mp (SSet.yonedaEquiv g).property
    unfold familyAt at h
    have w : (SSet.yonedaEquiv g).val = SSet.yonedaEquiv (g ≫ (core _).ι) := rfl
    erw [w,Equiv.symm_apply_apply] at h
    exact h⟩

def labelEquiv (m : SimplexCategory) :
    Label true A B m ≃ Label false one (homObj A B) m where
  toFun f := ⟨(ρ_ _).hom ≫ send A B f,by intro h; contradiction⟩
  invFun g := receive A B ((ρ_ _).inv ≫ g.val)
  left_inv f := by
    apply Subtype.ext
    change (β_ _ _).hom ≫ uncurry (((ρ_ _).inv ≫ (ρ_ _).hom ≫ send A B f) ≫ (core _).ι) = _
    rw [Iso.inv_hom_id_assoc,send_ι,untranspose]
  right_inv g := by
    apply Subtype.ext
    change (ρ_ _).hom ≫ send A B (receive A B ((ρ_ _).inv ≫ g.val)) = g.val
    apply (cancel_mono (core _).ι).mp
    rw [Category.assoc,send_ι,transposeLabel]
    dsimp only [receive]
    rw [← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry,
      ← Category.assoc]
    erw [Iso.hom_inv_id_assoc]

def labels : Change true A B false one (homObj A B) where
  e := labelEquiv A B
  nat {m l} α f := by
    apply Subtype.ext
    change (ρ_ _).hom ≫ send A B (reindex α f) =
      (stdSimplex.map α ▷ _) ≫ (ρ_ _).hom ≫ send A B f
    rw [← Category.assoc,rightUnitor_naturality,Category.assoc]
    congr 1

lemma weakPre {U V W : SSet.{u}} (i : U ≅ V) {f : V ⟶ W} (h : Mot.WeakEquivalence f) :
    Mot.WeakEquivalence (i.hom ≫ f) := by
  obtain ⟨D,E,a,b,g,ha,hb,e,h₀,hπ⟩ := h
  exact ⟨D,E,i.hom ≫ a,b,g,anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) ha,
    hb,by simp [e],h₀,hπ⟩

lemma canonical :
    ∃ e : fiber true A B ⟶ SSet.uliftFunctor.{u+1,u}.obj (homCore A B),
      Mot.WeakEquivalence e := by
  obtain ⟨_,f,hf⟩ := MotMappingEnriched.homSpaces
    (pt false one ⦋0⦌) (pt false (homObj A B) ⦋0⦌)
  let i : Mapping (𝟙_ SSet) (homCore A B) ≅ homCore A B :=
    (MonoidalClosed.unitNatIso.app _).symm
  exact ⟨_,weakPostIso (weakPre (fiberIso (labels A B)) hf)
    (SSet.uliftFunctor.{u+1,u}.mapIso i)⟩

lemma homComparison (x y : Vertex Categories.{u}) :
    ∃ e : mappingSpace x y ⟶ SSet.uliftFunctor.{u+1,u}.obj
      (core (Mapping (underlying x) (underlying y))).toSSet, Mot.WeakEquivalence e := by
  rw [vertex x,vertex y]
  exact canonical (x.ob 0) (y.ob 0)
end Panels

theorem levels_conditional : SmallCategories.Expected.levels.{u} :=
  ⟨simplexPoint,simplexPoint_val,fun m x =>
    ⟨levelKan m x,Panels.homComparison (simplexPoint m) x⟩⟩

/-! A coherent triangle gives a natural equivalence from the long
edge to the composite. Conversely such a path defines a triangle.
Applying this correspondence to both inverse triangles detects invertibility. -/
namespace Arrows
open Panels
variable {A B D : InfinityCategory.{u}} {m : SimplexCategory}
abbrev Simplex (n : ℕ) := CoherentSimplex Quasicategory.{u} true ⦋n⦌
abbrev point (A : InfinityCategory.{u}) : Vertex Categories.{u} := pt true A ⦋0⦌

def eval (f : Family m A.val B.val) (i : Index m) : A.val ⟶ B.val :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.const m.len i _)) (𝟙 _) ≫ f

lemma at_reindex (f : Label true A B m) {l : SimplexCategory} (α : l ⟶ m) (i : Index l) :
    eval (A := A) (B := B) (reindex α f).val i = eval (A := A) (B := B) f.val (α.toOrderHom i) := by
  change _ ≫ (stdSimplex.map α ▷ _) ≫ f.val = _
  rw [← Category.assoc]
  rfl

lemma name_at (f : Label true A B ⦋1⦌) (i : Fin 2) :
    (transposeLabel A B f).app _ (stdSimplex.const 1 i _) = Named (eval (A := A) (B := B) f.val i) := by
  have w : atVertex 1 i ≫ transposeLabel A B f = name (eval (A := A) (B := B) f.val i) := by
    apply uncurry_injective
    rw [uncurry_natural_left,transposeLabel,uncurry_curry,name,uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w _) PUnit.unit

lemma face_eval (f : Label true A B ⦋1⦌) (i : Fin 2) :
    (Mapping A.val B.val).δ i (SSet.yonedaEquiv (transposeLabel A B f)) =
      Named (eval (A := A) (B := B) f.val ((SimplexCategory.δ i).toOrderHom 0)) := by
  rw [← name_at f]
  change (Mapping A.val B.val).map (SimplexCategory.δ i).op _ = _
  rw [SSet.yonedaEquiv_naturality]
  rw [SSet.yonedaEquiv_comp]
  apply congrArg ((transposeLabel A B f).app _)
  apply stdSimplex.objEquiv.injective
  ext j : 3
  fin_cases j; rfl

lemma path_iff (f g : A.val ⟶ B.val) :
    NaturallyEquivalent f g ↔ ∃ z : Label true A B ⦋1⦌,
      eval (A := A) (B := B) z.val 0 = f ∧ eval (A := A) (B := B) z.val 1 = g := by
  have : B.val.Quasicategory := B.property
  constructor
  · rintro ⟨e⟩
    obtain ⟨a,ha⟩ := representative e.hom
    have h : Good a.edge := (good_iff a).mpr (by rw [ha]; exact e.isIso_hom)
    let z : Label true A B ⦋1⦌ := ⟨familyAt a.edge,by
      intro _
      apply (coreFamily_iff _).mp
      intro b
      change Good ((Mapping A.val B.val).map b.op a.edge)
      have casesB : b = 𝟙 _ ∨ b = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
          b = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
        have le := b.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
        have c : ∀ i j : Fin 2, i ≤ j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by decide
        rcases c _ _ le with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
        · left; ext k : 3; fin_cases k; exact l; exact r
        · right; left; ext k : 3; fin_cases k; exact l; exact r
        · right; right; ext k : 3; fin_cases k; exact l; exact r
      rcases casesB with rfl|rfl|rfl
      · simpa using h
      all_goals
        rw [op_comp,CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
        exact goodConstant _ _⟩
    have hz : transposeLabel A B z = SSet.yonedaEquiv.symm a.edge := by
      change curry ((β_ _ _).hom ≫ (β_ _ _).hom ≫ uncurry _) = _
      rw [← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry]
    have inj : Function.Injective (@Named A.val B.val) :=
      Function.LeftInverse.injective MotYonedaFree.Transport.unnameNamed
    refine ⟨z,inj ?_,inj ?_⟩
    · erw [← face_eval z 1,hz,Equiv.apply_symm_apply]
      exact a.src_eq
    · erw [← face_eval z 0,hz,Equiv.apply_symm_apply]
      exact a.tgt_eq
  · rintro ⟨z,rfl,rfl⟩
    let t := SSet.yonedaEquiv (transposeLabel A B z)
    have ht : Good t := coreEdge (C := Mapping A.val B.val) ⟨t,labelGood A B z⟩
    unfold NaturallyEquivalent
    have hi : IsIso (homMk (Edge.mk' t)) := ht
    erw [← face_eval z 1,← face_eval z 0]
    exact ⟨asIso (homMk (Edge.mk' t))⟩

def flat (f : A.val ⟶ B.val) : Label true A B m :=
  ⟨snd _ _ ≫ f,fun _ _ x => good_map f (goodConstant _ x)⟩

def arrow (f : A.val ⟶ B.val) : Simplex.{u} 1 where
  ob := side A B
  act i j k s h := (entry i j (fun _ _ => flat (A := A) (B := B) (m := k) f)
    (((h.2 0).2.2 (h.2 0).1).2)).val
  inv i j k s h := (entry i j (fun _ _ => flat (A := A) (B := B) (m := k) f)
    (((h.2 0).2.2 (h.2 0).1).2)).property
  natural _ _ _ _ _ _ _ _ := entry_pre _ _ _ _ (fun _ _ => rfl)
  unit _ _ _ _ _ x := by rw [entry_id]; rfl
  comp _ _ _ _ _ _ _ _ _ _ _ := entry_union _ _ _ _ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

lemma normal (E : Simplex.{u} 1) :
    E = arrow (A := E.ob 0) (B := E.ob 1) (edgeFunctor E) := by
  apply eqActs
  · funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  intro i j k s h
  change Fin 2 at i j
  fin_cases i <;> fin_cases j
  · exact heq_of_eq (act_id E h)
  · obtain rfl := MotMappingEnriched.allFlag h
    apply heq_of_eq
    erw [E.natural _ _ _ _ (MotMappingEnriched.edgeFlag ⦋0⦌) _ (k.const ⦋0⦌ 0)
      (MotMappingEnriched.edgeFlag k)]
    rfl
  · have bad : (1 : Fin 2) ≤ 0 := ((h.2 0).2.2 (h.2 0).1).2
    contradiction
  · exact heq_of_eq (act_id E h)

def edge (f : A.val ⟶ B.val) : Edge (point A) (point B) :=
  Edge.mk (arrow (A := A) (B := B) f) (vertex _) (vertex _)

def objs (A B D : InfinityCategory.{u}) : Fin 3 → InfinityCategory.{u}
  | 0 => A
  | 1 => B
  | 2 => D

variable (f : A.val ⟶ B.val) (g : B.val ⟶ D.val) (H : Label true A D ⦋1⦌)

def pathAct (i j : Fin 3) (v : m ⟶ ⦋1⦌) (h : i ≤ j) :
    Label true (objs A B D i) (objs A B D j) m :=
  match i,j with
  | 0,0 => flat (A := A) (B := A) (𝟙 _)
  | 1,1 => flat (A := B) (B := B) (𝟙 _)
  | 2,2 => flat (A := D) (B := D) (𝟙 _)
  | 0,1 => flat (A := A) (B := B) f
  | 1,2 => flat (A := B) (B := D) g
  | 0,2 => reindex v H
  | 1,0 | 2,0 | 2,1 => False.elim (by revert h; decide)

variable {i j k : Fin 3} {s t r : Flag ⦋2⦌ m}
open Classical in
def time (s : Flag ⦋2⦌ m) (h : Monotone s) : m ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun x => if 1 ∈ s x then 1 else 0,by
    intro x y l
    dsimp only
    split_ifs with u v v
    · exact le_rfl
    · exact (v (h l u)).elim
    · exact Fin.zero_le _
    · exact le_rfl⟩

lemma path_nat (v : m ⟶ ⦋1⦌) (h : i ≤ j) {l : SimplexCategory} (α : l ⟶ m) :
    pathAct f g H i j (α ≫ v) h = reindex α (pathAct f g H i j v h) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl

lemma path_unit (v : m ⟶ ⦋1⦌) (h : i ≤ i) :
    (pathAct f g H i i v h).val = snd _ _ := by fin_cases i <;> rfl

lemma path_comp (h : Admissible i j s) (u : Admissible j k t) (w : Admissible i k r)
    (e : ∀ a, r a = s a ∪ t a) (top : eval (A := A) (B := D) H.val 1 = f ≫ g)
    (ij : i ≤ j) (jk : j ≤ k) (ik : i ≤ k) :
    ∀ x, run (pathAct f g H i k (time r w.1) ik).val x =
      run (pathAct f g H j k (time t u.1) jk).val
        (run (pathAct f g H i j (time s h.1) ij).val x) := by
  obtain rfl|l := eq_or_lt_of_le ij
  · have : r = t := funext fun a => by
      rw [e,MotMappingCore.LongHom.singletonFlag h,Set.union_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr (u.2 a).1)]
    subst r
    rw [path_unit]
    exact fun _ => rfl
  obtain rfl|q := eq_or_lt_of_le jk
  · have : r = s := funext fun a => by
      rw [e,MotMappingCore.LongHom.singletonFlag u,Set.union_eq_self_of_subset_right
        (Set.singleton_subset_iff.mpr (h.2 a).2.1)]
    subst r
    rw [path_unit]
    exact fun _ => rfl
  obtain ⟨rfl,rfl,rfl⟩ := (show ∀ i j k : Fin 3, i < j → j < k → i = 0 ∧ j = 1 ∧ k = 2 by decide)
    i j k l q
  have eq : time r w.1 = m.const ⦋1⦌ 1 := by
    ext a : 3
    have hm : 1 ∈ r a := by rw [e]; exact Or.inl (h.2 a).2.1
    unfold time; exact ite_eq_left hm
  rw [eq]
  intro x
  change (eval (A := A) (B := D) H.val 1).app _ x = (f ≫ g).app _ x
  rw [top]

lemma leFlag (h : Admissible i j s) : i ≤ j := ((h.2 0).2.2 (h.2 0).1).2

def tri (top : eval (A := A) (B := D) H.val 1 = f ≫ g) : Simplex 2 where
  ob := objs A B D
  act i j _ s h := (pathAct f g H i j (time s h.1) (leFlag h)).val
  inv i j _ s h := (pathAct f g H i j (time s h.1) (leFlag h)).property
  natural i j _ s h _ α _ := congrArg Subtype.val (path_nat f g H (time s h.1) (leFlag h) α)
  unit _ _ _ _ _ x := by rw [path_unit]; rfl
  comp _ _ _ _ _ _ _ h u w e := path_comp f g H h u w e top _ _ _

lemma edge_comp {q : A.val ⟶ D.val} (w : NaturallyEquivalent q (f ≫ g)) :
    homMk (edge (A := A) (B := B) f) ≫ homMk (edge (A := B) (B := D) g) =
      homMk (edge (A := A) (B := D) q) := by
  obtain ⟨z,bot,top⟩ := (path_iff (A := A) (B := D) _ _).mp w
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk (tri f g z top) ?_ ?_ ?_
  · exact normal _
  · exact normal _
  · let E := Categories.δ 1 (tri f g z top)
    have eq : edgeFunctor E = q := by
      let s := imageFlag (SimplexCategory.δ (1 : Fin 3)) (fun _ : Index ⦋0⦌ => Set.univ)
      let h := admissible_image (SimplexCategory.δ (1 : Fin 3)) (MotMappingEnriched.edgeFlag ⦋0⦌)
      have zero : time s h.1 = ⦋0⦌.const ⦋1⦌ 0 := by
        ext a : 3
        have hm : (1 : Fin 3) ∉ s a := by
          rintro ⟨i,_,hi⟩
          change Fin 2 at i
          fin_cases i <;> contradiction
        unfold time; exact ite_eq_right hm
      change eval (A := A) (B := D) (reindex (time s h.1) z).val 0 = q
      rw [at_reindex,zero]
      exact bot
    exact (normal E).trans (congrArg (fun p : A.val ⟶ D.val => arrow (A := A) (B := D) p) eq)

lemma edge_id (A : InfinityCategory.{u}) :
    homMk (edge (A := A) (B := A) (𝟙 _)) = 𝟙 _ := by
  rw [← homMk_id]
  apply congrArg homMk
  apply Edge.ext
  exact (normal (Categories.σ 0 (point A))).symm

theorem of_equivalence (E : Simplex.{u} 1) (h : CategoricalEquivalence (edgeFunctor E)) :
    Good (C := Categories) E := by
  obtain ⟨q,h₁,h₂⟩ := h
  rw [normal E]
  apply (good_iff (edge (A := E.ob 0) (B := E.ob 1) (edgeFunctor E))).mpr
  refine ⟨homMk (edge (A := E.ob 1) (B := E.ob 0) q),?_,?_⟩
  · rw [edge_comp _ _ (q := 𝟙 _) ⟨h₁.some.symm⟩,edge_id]
  · rw [edge_comp _ _ (q := 𝟙 _) ⟨h₂.some.symm⟩,edge_id]

def span : Flag ⦋2⦌ ⦋1⦌ := fun i => {j | j = 0 ∨ j = 2 ∨ i = 1}

lemma span_ok : Admissible 0 2 span := by
  refine ⟨?_,fun _ => ⟨Or.inl rfl,Or.inr (Or.inl rfl),fun j _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  intro i j h k hk
  rcases hk with l|l|l
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  · exact Or.inr (Or.inr (le_antisymm (Fin.le_last j) (l ▸ h)))

def track (U : Simplex.{u} 2) : Label true (U.ob 0) (U.ob 2) ⦋1⦌ :=
  ⟨U.act _ _ _ _ span_ok,U.inv _ _ _ _ span_ok⟩

abbrev flag (j : Fin 3) : Flag ⦋2⦌ ⦋0⦌ :=
  imageFlag (SimplexCategory.δ j) (fun _ => Set.univ)

lemma flags (j : Fin 3) :
    Admissible ((SimplexCategory.δ j).toOrderHom 0) ((SimplexCategory.δ j).toOrderHom 1)
      (flag j) := admissible_image _ (MotMappingEnriched.edgeFlag ⦋0⦌)

lemma track_eval (U : Simplex.{u} 2) (i : Fin 2) {s : Flag ⦋2⦌ ⦋0⦌}
    (h : Admissible 0 2 s) (e : s = fun _ => span i) :
    eval (A := U.ob 0) (B := U.ob 2) (track U).val i =
    eval (A := U.ob 0) (B := U.ob 2) (U.act _ _ _ _ h) 0 := by
  subst s
  erw [U.natural _ _ _ _ span_ok _ (⦋0⦌.const ⦋1⦌ i) h]
  exact (at_reindex (track U) (⦋0⦌.const ⦋1⦌ i) 0).symm

lemma track_law (U : Simplex.{u} 2) :
    NaturallyEquivalent (edgeFunctor (Categories.δ 1 U))
      (edgeFunctor (Categories.δ 2 U) ≫ edgeFunctor (Categories.δ 0 U)) := by
  apply (path_iff (A := U.ob 0) (B := U.ob 2) _ _).mpr
  refine ⟨track U,track_eval U 0 (flags 1) ?_,?_⟩
  · funext i
    ext j
    change (∃ x : Fin 2, x ∈ (Set.univ : Set (Fin 2)) ∧
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom x = j) ↔ j = 0 ∨ j = 2 ∨ (0 : Fin 2) = 1
    simp only [Set.mem_univ,true_and,Fin.exists_fin_two]
    fin_cases j <;> decide
  · let s : Flag ⦋2⦌ ⦋0⦌ := fun _ => span 1
    have h : Admissible 0 2 s := admissible_image' span_ok (⦋0⦌.const ⦋1⦌ 1)
    have join : ∀ i, s i = flag 2 i ∪ flag 0 i := by
      intro i
      ext j
      simp only [s,span,Set.mem_ofPred_eq,flag,imageFlag,Set.mem_union,Set.mem_image,
        Set.mem_univ,true_and]
      fin_cases j <;> decide
    erw [track_eval U 1 h rfl,composition U (flags 2) (flags 0) h join]
    rfl

/-- The underlying simplicial map with endpoints transported to those of the edge. -/
def edgeMap {x y : Vertex Categories.{u}} (e : Edge x y) : underlying x ⟶ underlying y :=
  eqToHom (congrArg underlying e.src_eq.symm) ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

lemma edgeMap_id (x : Vertex Categories.{u}) : edgeMap (Edge.id x) = 𝟙 _ := by
  rw [vertex x]
  rfl

lemma edgeMap_comp {x y z : Vertex Categories.{u}} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : e.CompStruct f g) : NaturallyEquivalent (edgeMap e ≫ edgeMap f) (edgeMap g) := by
  obtain ⟨e,es,et⟩ := e
  obtain ⟨f,fs,ft⟩ := f
  obtain ⟨g,gs,gt⟩ := g
  obtain ⟨t,h,k,l⟩ := s
  subst_vars
  exact ⟨(track_law t).some.symm⟩

lemma inverse_law {x y : Vertex Categories.{u}} {e : Edge x y} {q : Edge y x}
    (s : e.CompStruct q (Edge.id x)) :
    NaturallyEquivalent (edgeMap e ≫ edgeMap q) (𝟙 (underlying x)) :=
  Eq.mp (congrArg (NaturallyEquivalent (edgeMap e ≫ edgeMap q)) (edgeMap_id x))
    (edgeMap_comp s)

/-- Represent the inverse in the homotopy category by an edge. The two
inverse laws lift to triangles, so their tracks witness natural equivalences. -/
lemma equivalence_edge {x y : Vertex Categories.{u}} (e : Edge x y) [IsIso (homMk e)] :
    CategoricalEquivalence (edgeMap e) := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨q,hq⟩ := representative (inv (homMk e))
  obtain ⟨s⟩ := triangle e q (.id _) (by erw [hq,IsIso.hom_inv_id,homMk_id])
  obtain ⟨t⟩ := triangle q e (.id _) (by erw [hq,IsIso.inv_hom_id,homMk_id])
  exact ⟨edgeMap q,inverse_law s,inverse_law t⟩

lemma equivalence_of_iso (E : Simplex.{u} 1) (h : Good (C := Categories) E) :
    CategoricalEquivalence (edgeFunctor E) := by
  let e := Edge.mk' (X := Categories) E
  have : IsIso (homMk e) := h
  have eq : edgeMap e = edgeFunctor E := by
    change 𝟙 _ ≫ edgeFunctor E ≫ 𝟙 _ = edgeFunctor E
    rw [Category.id_comp,Category.comp_id]
  exact Eq.mp (congrArg CategoricalEquivalence eq) (equivalence_edge e)

theorem iso_iff (E : Simplex.{u} 1) :
    IsIso (homMk (Edge.mk' (X := Categories) E)) ↔ CategoricalEquivalence (edgeFunctor E) :=
  ⟨equivalence_of_iso E,of_equivalence E⟩

end Arrows

/-! Postcomposition acts on crossing labels. Homotopies use the last
lower vertex of each flag. To form the composition triangle, collapse the
two upper levels and apply the given functor on flags ending at level two. -/
namespace Post
open Panels MotMappingCore
open MotMappingEnriched (lastLower last_image last_spec last_union)
variable {A B D E : InfinityCategory.{u}} {m n l : SimplexCategory}
    {T U : SSet.{u+1}}

lemma mixed (f : Label true B D m) (a : ⦋1⦌ ⟶ m) (b : B.val _⦋1⦌) (hb : Good b) :
    Good (f.val.app _ (stdSimplex.objEquiv.symm a,b)) := by
  have h := MotCategoriesQuasi.runGood (reindex a f).val ((reindex a f).property rfl) b hb
  change Good (f.val.app _ (stdSimplex.objEquiv.symm (𝟙 _ ≫ a),b)) at h
  rwa [Category.id_comp] at h

def mul (f : Label true A B m) (g : Label true B D m) : Label true A D m :=
  ⟨CartesianMonoidalCategory.lift (fst _ _) f.val ≫ g.val,fun _ a x =>
    mixed g a _ (f.property rfl a x)⟩

abbrev Hom (A B : InfinityCategory.{u}) := fiber true A B

def postLabel (g : B.val ⟶ D.val) (f : Label true A B m) : Label true A D m :=
  ⟨f.val ≫ g,fun _ a x => good_map g (f.property rfl a x)⟩

lemma postLabel_pre (g : B.val ⟶ D.val) (f : Label true A B m) (α : l ⟶ m) :
    postLabel (D := D) g (reindex α f) = reindex α (postLabel g f) :=
  Subtype.ext (Category.assoc _ _ _)

def push (g : B.val ⟶ D.val) (R : Record true A B T) : Record true A D T where
  read {_ _} p z {_ _ _} h e v := postLabel (D := D) g (R.read p z h e v)
  horiz {_ _ _} p z {_ _ _} α h e v := by rw [R.horiz]
  vert {_ _ _} p z {_ _ _} α h e v := by rw [R.vert,postLabel_pre]
  front {_ _} p z {_ _ _ _ _ _} h g w j e u v := by rw [R.front p z h g w j e u v]
  back {_ _} p z {_ _ _ _ _ _} h g w j e u v := by rw [R.back p z h g w j e u v]

def act (A : InfinityCategory.{u}) {B D : InfinityCategory.{u}} (g : B.val ⟶ D.val) :
    Hom A B ⟶ Hom A D :=
  (decode true A D _).symm (push (D := D) g (decode true A B _ (𝟙 _)))

lemma read_act (g : B.val ⟶ D.val) (f : T ⟶ Hom A B) :
    decode true A D T (f ≫ act (D := D) A g) = push (D := D) g (decode true A B T f) := by
  have h : decode true A D _ (act (B := B) (D := D) A g) =
      push (D := D) g (decode true A B _ (𝟙 _)) := Equiv.apply_symm_apply _ _
  apply rec_ext
  funext n m p z a b s u e v
  rw [decode_pre,h]
  change postLabel (D := D) g ((decode true A B _ (𝟙 _)).read p (f.app _ z) u e v) =
    postLabel (D := D) g ((decode true A B T f).read p z u e v)
  rw [← decode_pre,Category.comp_id]

lemma act_comp (A : InfinityCategory.{u}) (g : B.val ⟶ D.val) (h : D.val ⟶ E.val) :
    act (B := B) (D := D) A g ≫ act (D := E) A h = act (B := B) (D := E) A (g ≫ h) := by
  apply (decode true A E _).injective
  rw [read_act,act,act,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply rec_ext
  funext n m p z a b s u e v
  exact Subtype.ext (Category.assoc _ _ _)

lemma act_id (A B : InfinityCategory.{u}) :
    act (B := B) (D := B) A (𝟙 _) = 𝟙 _ := by
  apply (decode true A B _).injective
  rw [act,Equiv.apply_symm_apply]
  apply rec_ext
  funext n m p z a b s u e v
  exact Subtype.ext (Category.comp_id _)

lemma mul_pre (f : Label true A B m) (g : Label true B D m) (α : l ⟶ m) :
    mul (reindex α f) (reindex α g) = reindex α (mul f g) := by
  apply Subtype.ext
  ext k x
  rfl

lemma reindex_comp (f : Label true A B m) (α : l ⟶ m) (β : n ⟶ l) :
    reindex (β ≫ α) f = reindex β (reindex α f) := by
  apply Subtype.ext
  ext k x
  rfl

def vary (g : Label true B D ⦋1⦌) (R : Record true A B T) : Record true A D (T ⊗ Δ[1]) where
  read {_ _} p z {_ _ _} h e v := mul (R.read p z.1 h e v)
    (reindex (lastLower p h e ≫ stdSimplex.objEquiv z.2) g)
  horiz {_ _ _} p z {_ _ _} α h e v := by
    change mul (R.read _ (T.map α.op z.1) _ _ _)
      (reindex (lastLower (α ≫ p) h e ≫ α ≫ stdSimplex.objEquiv z.2) g) = _
    rw [R.horiz,last_image,Category.assoc]
  vert {_ _ _} p z {_ _ _} α h e v := by
    have w : lastLower p (admissible_image' h α) e = α ≫ lastLower p h e := by
      ext i : 3
      exact (last_spec p _ e i).unique (last_spec p h e _)
    rw [R.vert,w,Category.assoc,reindex_comp g _ α,mul_pre]
  front {_ _} p z {_ _ _ _ _ _} h u w j e b v := by
    rw [R.front p z.1 h u w j e b v,(last_union p h u w j e).1 b]
  back {_ _} p z {_ _ _ _ _ _} h u w j e b v := by
    rw [R.back p z.1 h u w j e b v,(last_union p h u w j e).2 b]

def deform (A : InfinityCategory.{u}) (g : Label true B D ⦋1⦌) :
    Hom A B ⊗ Δ[1] ⟶ Hom A D :=
  (decode true A D _).symm (vary g (decode true A B _ (𝟙 _)))

lemma mul_end (f : Label true A B m) (g : Label true B D ⦋1⦌) (i : Fin 2) :
    mul f (reindex (m.const ⦋1⦌ i) g) =
      postLabel (D := D) (Arrows.eval (A := B) (B := D) g.val i) f := by
  apply Subtype.ext
  ext n x
  rfl

lemma deform_end (A : InfinityCategory.{u}) (g : Label true B D ⦋1⦌) (i : Fin 2) :
    MotKan.endpoint _ i ≫ deform A g =
      act (B := B) (D := D) A (Arrows.eval (A := B) (B := D) g.val i) := by
  apply (decode true A D _).injective
  apply rec_ext
  funext n m p z a b s h e v
  rw [decode_pre,deform,act,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact mul_end _ _ _

lemma kan (A B : InfinityCategory.{u}) : (Hom A B).KanComplex := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  exact mappingKan (Arrows.point A) (Arrows.point B)

lemma step (A : InfinityCategory.{u}) {f g : B.val ⟶ D.val} (h : NaturallyEquivalent f g) :
    MotMappingCopowers.Step (act (B := B) (D := D) A f) (act (B := B) (D := D) A g) := by
  obtain ⟨z,rfl,rfl⟩ := (Arrows.path_iff (A := B) (B := D) f g).mp h
  exact ⟨deform A z,deform_end A z 0,deform_end A z 1⟩

lemma weak (A : InfinityCategory.{u}) (g : B.val ⟶ D.val) (h : CategoricalEquivalence g) :
    Mot.WeakEquivalence (act (B := B) (D := D) A g) := by
  obtain ⟨r,hr,kr⟩ := h
  have := kan A B
  have := kan A D
  apply MotMappingCopowers.isoOfInverse _ (act (B := D) (D := B) A r)
  · rw [act_comp,← act_id]
    exact .rel _ _ (step A hr)
  · rw [act_comp,← act_id]
    exact .rel _ _ (step A kr)

open Arrows (objs flat)
abbrev collapse := SimplexCategory.σ (1 : Fin 2)
abbrev height (i : Fin 3) := collapse.toOrderHom i
abbrev Data (A B : InfinityCategory.{u}) (i j : Fin 3) (m : SimplexCategory) :=
  Input true A B (height i) (height j) m

variable (g : B.val ⟶ D.val) (R : Record true A B T)
def factor (g : B.val ⟶ D.val) (i j : Fin 3) (f : Data A B i j m) (h : i ≤ j) :
    Label true (objs A B D i) (objs A B D j) m :=
  match i,j with
  | 0,0 => flat (A := A) (B := A) (𝟙 _)
  | 1,1 => flat (A := B) (B := B) (𝟙 _)
  | 2,2 => flat (A := D) (B := D) (𝟙 _)
  | 0,1 => f rfl rfl
  | 0,2 => postLabel (D := D) g (f rfl rfl)
  | 1,2 => flat (A := B) (B := D) g
  | 1,0 | 2,0 | 2,1 => False.elim (by revert h; decide)

variable {i j k : Fin 3}
lemma factor_unit (f : Data A B i i m) (h : i ≤ i) :
    (factor (D := D) g i i f h).val = snd _ _ := by fin_cases i <;> rfl

lemma factor_nat (f : Data A B i j m) (q : Data A B i j l) (h : i ≤ j) (α : l ⟶ m)
    (w : ∀ e v, q e v = reindex α (f e v)) :
    factor (D := D) g i j q h = reindex α (factor (D := D) g i j f h) := by
  fin_cases i <;> fin_cases j <;> try first | contradiction | rfl
  · exact w rfl rfl
  exact (congrArg (postLabel (D := D) g) (w rfl rfl)).trans (postLabel_pre _ _ _)

lemma factor_comp (f : Data A B i j m) (q : Data A B j k m) (r : Data A B i k m)
    (h : i ≤ j) (u : j ≤ k) (w : i ≤ k)
    (fr : ∀ e b v, r e v = q b v) (bk : ∀ e b v, r e v = f e b) :
    ∀ x, run (factor (D := D) g i k r w).val x = run (factor (D := D) g j k q u).val
      (run (factor (D := D) g i j f h).val x) := by
  obtain rfl|l := eq_or_lt_of_le h
  · have eq : r = q := funext fun e => funext fun v => fr e e v
    subst r
    rw [factor_unit]; exact fun _ => rfl
  obtain rfl|a := eq_or_lt_of_le u
  · have eq : r = f := funext fun e => funext fun v => bk e v v
    subst r
    rw [factor_unit]; exact fun _ => rfl
  obtain ⟨rfl,rfl,rfl⟩ := (show ∀ i j k : Fin 3, i < j → j < k → i = 0 ∧ j = 1 ∧ k = 2 by decide)
    i j k l a
  intro x
  change g.app _ (run (r rfl rfl).val x) = g.app _ (run (f rfl rfl).val x)
  rw [bk rfl rfl rfl]

variable (p : n ⟶ ⦋2⦌) (z : T.obj (op n))

lemma ordered {a b : Index n} {s : Flag n m} (h : Admissible a b s) :
    p.toOrderHom a ≤ p.toOrderHom b :=
  p.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2)

def triangle : CoherentSimplex Quasicategory true n where
  ob i := objs A B D (p.toOrderHom i)
  act _ _ _ _ h := (factor (D := D) g _ _ (R.read (p ≫ collapse) z h) (ordered p h)).val
  inv _ _ _ _ h := (factor (D := D) g _ _ (R.read (p ≫ collapse) z h) (ordered p h)).property
  natural _ _ _ _ h _ α _ := congrArg Subtype.val
    (factor_nat (D := D) g _ _ (ordered p h) α (R.vert (p ≫ collapse) z α h))
  unit _ _ _ _ _ _ := by erw [factor_unit]; rfl
  comp _ _ _ _ _ _ _ h u w v := factor_comp (D := D) g _ _ _ _ _ _
    (R.front (p ≫ collapse) z h u w v) (R.back (p ≫ collapse) z h u w v)

lemma triangle_nat (α : l ⟶ n) :
    triangle (D := D) g R (α ≫ p) (T.map α.op z) =
      CoherentSimplex.restrict α (triangle (D := D) g R p z) := by
  refine eqActs rfl ?_
  intro i j k t h
  apply heq_of_eq
  have e : R.read ((α ≫ p) ≫ collapse) (T.map α.op z) h =
      R.read (p ≫ collapse) z (admissible_image α h) :=
    funext fun a => funext fun b => R.horiz (p ≫ collapse) z α h a b
  exact congrArg (fun f => (factor (D := D) g _ _ f (ordered (α ≫ p) h)).val) e

def diagram : Δ[2] ⊗ T ⟶ Categories.{u} where
  app _ := ↾fun x => triangle (D := D) g R (stdSimplex.objEquiv x.1) x.2
  naturality := by
    intro n k α
    ext x
    exact triangle_nat g R _ _ α.unop

variable (q : n ⟶ ⦋1⦌)
lemma read_eq {q q' : n ⟶ ⦋1⦌} (e : q = q') {a b : Index n} {s : Flag n m}
    (h : Admissible a b s) (u v u' v') :
    R.read q z h u v = R.read q' z h u' v' := by subst q'; rfl

lemma short : triangle (D := D) g R (q ≫ SimplexCategory.δ 2) z = build q z R := by
  apply eqActs
  · funext i
    change objs A B D ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side A B (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have e : (q ≫ SimplexCategory.δ 2) ≫ collapse = q := by
    rw [Category.assoc,show SimplexCategory.δ 2 ≫ collapse = 𝟙 _ by
      ext i : 3; fin_cases i <;> rfl,Category.comp_id]
  have u := ordered (q ≫ SimplexCategory.δ 2) h
  have v := MotMappingEnriched.ordered q h
  generalize_proofs
  dsimp only [triangle,build]
  have step : ∀ (a b : Fin 2) (f : Data A B
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom b) k)
      (y : Input true A B a b k) (u v),
      (∀ l r s t, f l r = y s t) →
      HEq (factor (D := D) g _ _ f u).val (entry _ _ y v).val := by
    intro a b f y l r w
    fin_cases a <;> fin_cases b <;> try first | contradiction | rfl
    exact heq_of_eq (congrArg Subtype.val (w rfl rfl rfl rfl))
  exact step _ _ _ _ u v (read_eq R z e h)

lemma long : triangle (D := D) g R (q ≫ SimplexCategory.δ 1) z = build q z (push (D := D) g R) := by
  apply eqActs
  · funext i
    change objs A B D ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side A D (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have e : (q ≫ SimplexCategory.δ 1) ≫ collapse = q := by
    rw [Category.assoc,show SimplexCategory.δ 1 ≫ collapse = 𝟙 _ by
      ext i : 3; fin_cases i <;> rfl,Category.comp_id]
  have u := ordered (q ≫ SimplexCategory.δ 1) h
  have v := MotMappingEnriched.ordered q h
  generalize_proofs
  dsimp only [triangle,build]
  have step : ∀ (a b : Fin 2) (f : Data A B
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (1 : Fin 3)).toOrderHom b) k)
      (y : Input true A D a b k) (u v),
      (∀ l r s t, postLabel (D := D) g (f l r) = y s t) →
      HEq (factor (D := D) g _ _ f u).val (entry _ _ y v).val := by
    intro a b f y l r w
    fin_cases a <;> fin_cases b <;> try first | contradiction | rfl
    exact heq_of_eq (congrArg Subtype.val (w rfl rfl rfl rfl))
  exact step _ _ _ _ u v (fun l r s t => congrArg (postLabel (D := D) g) (read_eq R z e h l r s t))

lemma last : triangle (D := D) g R (q ≫ SimplexCategory.δ 0) z =
    CoherentSimplex.restrict q (Arrows.arrow (A := B) (B := D) g) := by
  apply eqActs
  · funext i
    change objs A B D ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side B D (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have step : ∀ (a b : Fin 2) (f : Data A B
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (0 : Fin 3)).toOrderHom b) k)
      (u v), HEq (factor (D := D) g _ _ f u).val (entry a b
        (fun _ _ => flat (m := k) (A := B) (B := D) g) v).val := by
    intro a b f u v
    fin_cases a <;> fin_cases b <;> first | contradiction | rfl
  exact step _ _ _ (ordered (q ≫ SimplexCategory.δ 0) h) (MotMappingEnriched.ordered q h)

lemma panel_decode (f : T ⟶ Hom A B) :
    (panel (decode true A B T f)).H = uncurry (f ≫ forgetEndpoints _ _) := by
  have h : panel (decode true A B T f) = panels true A B T f :=
    (encode true A B T).symm_apply_apply _
  rw [h]
  rfl

lemma short_face (f : T ⟶ Hom A B) :
    curry (diagram (D := D) g (decode true A B T f)) ≫ edgeRestriction _ 2 =
    f ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  erw [edgeRestriction,uncurry_pre_app,uncurry_curry,← panel_decode]
  ext m x
  exact short _ _ _ _

lemma long_face (f : T ⟶ Hom A B) :
    curry (diagram (D := D) g (decode true A B T f)) ≫ edgeRestriction _ 1 =
    (f ≫ act (D := D) A g) ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  erw [edgeRestriction,uncurry_pre_app,uncurry_curry,← panel_decode (f ≫ act (D := D) A g)]
  rw [read_act (D := D) g f]
  ext m x
  exact long _ _ _ _

lemma last_face (f : T ⟶ Hom A B) :
    curry (diagram (D := D) g (decode true A B T f)) ≫ edgeRestriction _ 0 =
    SSet.const (Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm (Arrows.arrow (A := B) (B := D) g))) := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry]
  ext m x
  exact last _ _ _ _

def passes (x : Vertex Categories.{u}) (a : Relations.Arrow Categories.{u}) : Prop :=
  ∃ (p : mappingSpace x (Categories.δ 1 a) ⟶ mappingSpace x (Categories.δ 0 a))
    (h : mappingSpace x (Categories.δ 1 a) ⟶ Mapping Δ[2] Categories),
    Mot.WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
    h ≫ edgeRestriction _ 0 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
    h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

lemma passes_arrow (A : InfinityCategory.{u}) (h : CategoricalEquivalence g) :
    passes (Arrows.point A) (Arrows.arrow (A := B) (B := D) g) := by
  unfold passes
  have src : Categories.δ 1 (Arrows.arrow (A := B) (B := D) g) = Arrows.point B := vertex _
  have tgt : Categories.δ 0 (Arrows.arrow (A := B) (B := D) g) = Arrows.point D := vertex _
  rw [src,tgt]
  refine ⟨act (B := B) (D := D) A g,
    curry (diagram (D := D) g (decode true A B _ (𝟙 _))),weak A g h,?_,?_,?_⟩
  · exact (short_face (D := D) g (𝟙 (Hom A B))).trans (Category.id_comp _)
  · exact last_face (D := D) g (𝟙 (Hom A B))
  · exact (long_face (D := D) g (𝟙 (Hom A B))).trans
      (congrArg (· ≫ forgetEndpoints _ _) (Category.id_comp _))

theorem passes_iso (x : Vertex Categories.{u}) (a : Relations.Arrow Categories.{u})
    (h : IsIso (homMk (Edge.mk' a))) : passes x a := by
  rw [vertex x,Arrows.normal a]
  exact passes_arrow (B := a.ob 0) (D := a.ob 1) (edgeFunctor a) (x.ob 0)
    ((Arrows.iso_iff a).mp h)

theorem tests_of_iso (d : ℕ → Vertex Categories.{u}) (a : Relations.Arrow Categories.{u})
    (h : IsIso (homMk (Edge.mk' a))) : Tests d a :=
  fun m => passes_iso (d m) a h

/-- Fixing the two short edges makes any test triangle equivalent to the
one constructed by postcomposing each crossing label. -/
lemma weak_of_passes (A : InfinityCategory.{u}) {B D : InfinityCategory.{u}} (g : B.val ⟶ D.val)
    (t : passes (Arrows.point A) (Arrows.arrow (A := B) (B := D) g)) :
    Mot.WeakEquivalence (act (B := B) (D := D) A g) := by
  unfold passes at t
  have src : Categories.δ 1 (Arrows.arrow (A := B) (B := D) g) = Arrows.point B := vertex _
  have tgt : Categories.δ 0 (Arrows.arrow (A := B) (B := D) g) = Arrows.point D := vertex _
  rw [src,tgt] at t
  obtain ⟨p,H,hp,l,r,d⟩ := t
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  have : (mappingSpace (Arrows.point A) (Arrows.point B)).KanComplex := kan A B
  refine (MotYoneda.triangleWeak (C := Categories)
    (x := Arrows.point A) (y := Arrows.point D)
    (a := p) (b := act (B := B) (D := D) A g)
    H (curry (diagram (D := D) g (decode true A B _ (𝟙 _)))) d ?_ ?_ ?_).mp hp
  · exact (long_face (D := D) g (𝟙 (Hom A B))).trans
      (congrArg (· ≫ forgetEndpoints _ _) (Category.id_comp _))
  · exact l.trans ((short_face (D := D) g (𝟙 (Hom A B))).trans (Category.id_comp _)).symm
  · exact r.trans (last_face (D := D) g (𝟙 (Hom A B))).symm

lemma weak_of_tests (d : ℕ → Vertex Categories.{u})
    (hd : ∀ m, underlying (d m) = Δ[m]) (a : Relations.Arrow Categories.{u})
    (t : Tests d a) (m : ℕ) :
    Mot.WeakEquivalence (act (B := a.ob 0) (D := a.ob 1)
      (⟨Δ[m],simplexQuasi m⟩ : InfinityCategory.{u}) (edgeFunctor a)) := by
  apply weak_of_passes
  have h : passes (d m) a := t m
  have hd' : (d m).ob 0 = (⟨Δ[m],simplexQuasi m⟩ : InfinityCategory.{u}) := Subtype.ext (hd m)
  rw [vertex (d m),hd',Arrows.normal a] at h
  exact h

end Post

namespace Compare
open Panels MotMappingCore
open MotMappingEnriched (lastLower last_image last_spec last_union)
variable {A B D : InfinityCategory.{u}} {m n l : SimplexCategory}

abbrev up (X : SSet.{u}) := SSet.uliftFunctor.{u+1,u}.obj X

def raw (A B : InfinityCategory.{u}) (x : (up (homCore A B)).obj (op n)) :
    Label true A B n :=
  receive A B (SSet.yonedaEquiv.symm x.down)

lemma raw_pre (x : (up (homCore A B)).obj (op n)) (α : l ⟶ n) :
    raw A B ((up (homCore A B)).map α.op x) = reindex α (raw A B x) := by
  apply Subtype.ext
  change _ ≫ uncurry (SSet.yonedaEquiv.symm ((homCore A B).map α.op x.down) ≫ _) = _
  rw [← SSet.yonedaEquiv_symm_naturality_left,Category.assoc,uncurry_natural_left]
  rfl

def canonical (A B : InfinityCategory.{u}) : Record true A B (up (homCore A B)) where
  read {_ _} p z {_ _ _} h e _ := reindex (lastLower p h e) (raw A B z)
  horiz {_ _ _} p z {_ _ _} α h e v := by rw [raw_pre,last_image,Post.reindex_comp]
  vert {_ _ _} p z {_ _ _} α h e v := by
    have w : lastLower p (admissible_image' h α) e = α ≫ lastLower p h e := by
      ext i : 3
      exact (last_spec p _ e i).unique (last_spec p h e _)
    rw [w,Post.reindex_comp]
  front {_ _} p z {_ _ _ _ _ _} h u w j e b v := by rw [(last_union p h u w j e).1 b]
  back {_ _} p z {_ _ _ _ _ _} h u w j e b v := by rw [(last_union p h u w j e).2 b]

def into (A B : InfinityCategory.{u}) : up (homCore A B) ⟶ Post.Hom A B :=
  (decode true A B _).symm (canonical A B)

def post (A : InfinityCategory.{u}) (g : B.val ⟶ D.val) :
    homCore A B ⟶ homCore A D := mapCore ((ihom A.val).map g)

lemma post_raw (g : B.val ⟶ D.val) (x : (up (homCore A B)).obj (op n)) :
    raw A D ((SSet.uliftFunctor.map (post (D := D) A g)).app _ x) =
      Post.postLabel (D := D) g (raw A B x) := by
  apply Subtype.ext
  change _ ≫ uncurry (SSet.yonedaEquiv.symm ((post (D := D) A g).app _ x.down) ≫ _) = _
  rw [← SSet.yonedaEquiv_symm_comp,Category.assoc]
  change _ ≫ uncurry (SSet.yonedaEquiv.symm x.down ≫ (core _).ι ≫ (ihom A.val).map g) = _
  rw [← Category.assoc,uncurry_natural_right,← Category.assoc]
  rfl

/-- The comparison commutes strictly with postcomposition. -/
lemma square (A : InfinityCategory.{u}) (g : B.val ⟶ D.val) :
    SSet.uliftFunctor.map (post (B := B) (D := D) A g) ≫ into A D =
      into A B ≫ Post.act (D := D) A g := by
  apply (decode true A D _).injective
  rw [Post.read_act]
  apply rec_ext
  funext n m p z a b s h e v
  rw [decode_pre,into,Equiv.apply_symm_apply,into,Equiv.apply_symm_apply]
  dsimp only [canonical,Post.push]
  rw [post_raw,Post.postLabel_pre]

abbrev unitMap (A B : InfinityCategory.{u}) : up (homCore A B) ≅
    MotMappingEnriched.lifted one (homObj A B) :=
  SSet.uliftFunctor.mapIso (MonoidalClosed.unitNatIso.app (homCore A B))

lemma unit_family (x : (up (homCore A B)).obj (op n)) :
    MotMappingEnriched.family one (homObj A B) (((unitMap A B).hom.app _ x).down) =
      (labelEquiv A B n (raw A B x)).val := by
  have h : send A B (raw A B x) = SSet.yonedaEquiv.symm x.down := by
    apply (cancel_mono (core _).ι).mp
    rw [send_ι,transposeLabel]
    dsimp only [raw,receive]
    rw [← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry]
  change (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm
    ((MonoidalClosed.unitNatIso.app (homCore A B)).hom.app _ x.down)) =
    (ρ_ _).hom ≫ send A B (raw A B x)
  rw [h,← SSet.yonedaEquiv_symm_comp,uncurry_natural_left]
  rfl

/-- The isomorphism represented by relabelling acts on families by the same
change of labels, in every parameter simplicial set. -/
lemma relabel {T : SSet.{u+1}} (f : T ⟶ Post.Hom A B) :
    decode false one (homObj A B) T (f ≫ (fiberIso (labels A B)).hom) =
      convertRecord (decode true A B T f) (labels A B) := by
  have h : decode false one (homObj A B) _ (fiberIso (labels A B)).hom =
      convertRecord (decode true A B _ (𝟙 _)) (labels A B) :=
    (decode false one (homObj A B) _).apply_symm_apply _
  apply rec_ext
  funext n m p z a b s u e v
  rw [decode_pre,h]
  change (labels A B).e m ((decode true A B _ (𝟙 _)).read p (f.app _ z) u e v) =
    (labels A B).e m ((decode true A B T f).read p z u e v)
  rw [← decode_pre,Category.comp_id]

lemma entry_select {X Y : Space.{u}} {i j : Fin 2}
    (f : Input false X Y i j m) (h : i ≤ j) :
    HEq (entry i j f h).val (MotMappingEnriched.select X Y i j h (fun e v => (f e v).val)) := by
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

lemma build_coherent (p : n ⟶ ⦋1⦌) (x : (up (homCore A B)).obj (op n)) :
    build p x (convertRecord (canonical A B) (labels A B)) =
      MotMappingEnriched.coherent p one (homObj A B)
        (MotMappingEnriched.family one (homObj A B) (((unitMap A B).hom.app _ x).down)) := by
  rw [unit_family]
  refine eqActs ?_ ?_
  · funext i
    change side one (homObj A B) (p.toOrderHom i) =
      MotMappingEnriched.side one (homObj A B) (p.toOrderHom i)
    generalize p.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j m s h
  refine (entry_select ((convertRecord (canonical A B) (labels A B)).read p x h)
    (MotMappingEnriched.ordered p h)).trans ?_
  apply heq_of_eq
  apply congrArg (MotMappingEnriched.select one (homObj A B) _ _ (MotMappingEnriched.ordered p h))
  funext e v
  exact congrArg Subtype.val ((labels A B).nat (lastLower p h e) (raw A B x))

/-- After changing labels the last-lower-vertex comparison is precisely
the prism comparison for maps from the point into the functor core. -/
lemma into_relabel (A B : InfinityCategory.{u}) :
    into A B ≫ (fiberIso (labels A B)).hom =
      (unitMap A B).hom ≫ MotMappingEnriched.reverse
        (pt false one ⦋0⦌) (pt false (homObj A B) ⦋0⦌) := by
  let X := pt false one.{u} ⦋0⦌
  let Y := pt false (homObj A B) ⦋0⦌
  apply MotMappingEnriched.Resolution.map_ext X Y
  have w (f : up (homCore A B) ⟶ fiber false one (homObj A B)) :
      uncurry (f ≫ forgetEndpoints _ _) = (panel (decode false one (homObj A B) _ f)).H :=
    congrArg Panel.H ((encode false one (homObj A B) _).symm_apply_apply
      (panels false one (homObj A B) _ f)).symm
  erw [w,relabel,into,Equiv.apply_symm_apply,MotMappingEnriched.Resolution.map_reverse]
  ext k z
  exact build_coherent (stdSimplex.objEquiv z.1) z.2

lemma intoWeak (A B : InfinityCategory.{u}) : Mot.WeakEquivalence (into A B) := by
  have hw : Mot.WeakEquivalence (MotMappingEnriched.reverse
      (pt false one.{u} ⦋0⦌) (pt false (homObj A B) ⦋0⦌)) :=
    MotMappingCopowers.reverseWeak one (homObj A B)
  have w := weakPre (unitMap A B) hw
  rw [← into_relabel] at w
  have v := weakPostIso w (fiberIso (labels A B)).symm
  erw [Category.assoc,Iso.symm_hom,Iso.hom_inv_id,Category.comp_id] at v
  exact v

/-- Lower both an inverse of the lifted map and the two homotopies. -/
lemma lowerWeak {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)
    (h : Mot.WeakEquivalence (SSet.uliftFunctor.{u+1,u}.map f)) : Mot.WeakEquivalence f := by
  have := MotMappingEnriched.liftKan X
  have := MotMappingEnriched.liftKan Y
  obtain ⟨r,s,t⟩ := MotMappingCopowers.inverse _ h
  have l := MotMappingCopowers.lowerRel (A := X) (B := X) (.rel _ _ t)
  have k := MotMappingCopowers.lowerRel (A := Y) (B := Y) (.rel _ _ s)
  exact MotMappingCopowers.isoOfInverse f (MotMappingExistence.Crossing.Coend.lowerMap r)
    (.symm _ _ l) (.symm _ _ k)

lemma weakPostOfAct (A : InfinityCategory.{u}) (g : B.val ⟶ D.val)
    (h : Mot.WeakEquivalence (Post.act (B := B) (D := D) A g)) :
    Mot.WeakEquivalence (post (B := B) (D := D) A g) := by
  have : (homCore A B).KanComplex := (homObj A B).property
  have : (homCore A D).KanComplex := (homObj A D).property
  have := MotMappingEnriched.liftKan (homCore A B)
  have := MotMappingEnriched.liftKan (homCore A D)
  have := Post.kan A B
  have := Post.kan A D
  apply lowerWeak
  apply (MotYoneda.weakCancelPost _ _ (intoWeak A D)).mp
  rw [square]
  exact (MotYoneda.weakCancelPost _ _ h).mpr (intoWeak A B)

end Compare

/-- The simplex tests compare postcomposition on all levels. Conservativity
applies in the original universe after lowering the homotopy inverses. -/
theorem detection_conditional : SmallCategories.Expected.detection.{u} := by
  intro d hd a
  refine ⟨⟨?_,Post.tests_of_iso d a⟩, Arrows.iso_iff a⟩
  intro t
  apply (Arrows.iso_iff a).mpr
  refine MotCategoriesConservative.conservative core (fun _ _ _ => Iff.rfl)
    _ _ (a.ob 0).property (a.ob 1).property (edgeFunctor a) ?_
  intro m
  let A : InfinityCategory.{u} := ⟨Δ[m],simplexQuasi m⟩
  refine ⟨Compare.post (B := a.ob 0) (D := a.ob 1) A (edgeFunctor a), ?_, rfl⟩
  exact Compare.weakPostOfAct A (edgeFunctor a) (Post.weak_of_tests d hd a t m)

end GeoVolumeTwo.MotCategories

universe v8_closure_cf5d8d2812f6d0b7_u0
theorem _root_.«GeoVolumeTwo».«MotCategories».«detection» : _root_.«GeoVolumeTwo».«Mot».«SmallCategories».«Expected».«detection».{v8_closure_cf5d8d2812f6d0b7_u0} :=
  @_root_.«GeoVolumeTwo».«MotCategories».«detection_conditional».{v8_closure_cf5d8d2812f6d0b7_u0}
theorem _root_.«GeoVolumeTwo».«MotCategories».«levels» : _root_.«GeoVolumeTwo».«Mot».«SmallCategories».«Expected».«levels».{v8_closure_cf5d8d2812f6d0b7_u0} :=
  @_root_.«GeoVolumeTwo».«MotCategories».«levels_conditional».{v8_closure_cf5d8d2812f6d0b7_u0}
theorem _root_.«GeoVolumeTwo».«MotCategories».«objects» : _root_.«GeoVolumeTwo».«Mot».«SmallCategories».«Expected».«objects».{v8_closure_cf5d8d2812f6d0b7_u0} :=
  @_root_.«GeoVolumeTwo».«MotCategories».«objects_conditional».{v8_closure_cf5d8d2812f6d0b7_u0}
theorem _root_.«GeoVolumeTwo».«MotCategories».«presentable» : _root_.«GeoVolumeTwo».«Mot».«SmallCategories».«Expected».«presentable».{v8_closure_cf5d8d2812f6d0b7_u0} :=
  @_root_.«GeoVolumeTwo».«MotCategories».«presentable_conditional».{v8_closure_cf5d8d2812f6d0b7_u0} (@_root_.«GeoVolumeTwo».«MotCategoriesComparison».«comparison».{v8_closure_cf5d8d2812f6d0b7_u0}) (@_root_.«GeoVolumeTwo».«Mot».«Transfer».«presentable».{v8_closure_cf5d8d2812f6d0b7_u0}) (@_root_.«GeoVolumeTwo».«MotRelations».«reflection».{(v8_closure_cf5d8d2812f6d0b7_u0 + 1), v8_closure_cf5d8d2812f6d0b7_u0})
