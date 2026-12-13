import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingExistenceCore
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingLimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotMappingLimits
open GeoVolumeTwo.Mot Mot.Kan MotMappingCore MotKan SSet Opposite
open MotMappingExistence.Crossing MotMappingExistence.Crossing.Limit
open MotMappingCore.LongHom MotMappingExistence.Crossing.Limit.Decoration
open HomotopicalAlgebra
variable {A B C E : SSet.{u}} {n m l : SimplexCategory}
  {a b c o : Index n} {s t r : Flag n m} {z : Frame.{u} n}

/-- The long hom missing from an inner horn can be filled over a prescribed
base. Insertion at the horn index moves the whole cube into the known box. -/
lemma boxLift (lo : a < o) (hi : o < b) (p : E ⟶ C) [Fibration p]
    (f : (box a b o : SSet) ⟶ E) (g : cube a b ⟶ C)
    (e : f ≫ p = (box a b o).ι ≫ g) :
    ∃ d : cube a b ⟶ E, (box a b o).ι ≫ d = f ∧ d ≫ p = g := by
  have zero : endpoint _ 0 ≫ insertAt.{u} lo hi = 𝟙 _ := by
    ext k x
    apply ULift.ext
    apply Subtype.ext
    funext i
    ext j
    change (j ∈ x.down.val i ∨ j = o ∧ (0 : Fin 2) = 1) ↔ j ∈ x.down.val i
    simp
  obtain ⟨H,_,w,h⟩ := MotKan.prism (box a b o) p 1 (insertAll lo hi ≫ f)
    (insertBox lo hi ≫ f) (insertAt lo hi ≫ g) (by rw [Category.assoc,e]; rfl)
    (by rw [Category.assoc,e]; rfl) rfl
  refine ⟨endpoint _ 0 ≫ H,?_,?_⟩
  · change endpoint _ 0 ≫ ((box a b o).ι ▷ Δ[1]) ≫ H = f
    rw [w,← Category.assoc,insertBox_zero lo hi,Category.id_comp]
  · rw [Category.assoc,h,← Category.assoc,zero,Category.id_comp]

lemma relativeBox (lo : a < o) (hi : o < b) [C.KanComplex] (p : A ⟶ B) [Mono p]
    (f : (box a b o : SSet) ⊗ B ⟶ C) (g : cube a b ⊗ A ⟶ C)
    (e : ((box a b o : SSet) ◁ p) ≫ f = ((box a b o).ι ▷ A) ≫ g) :
    ∃ d : cube a b ⊗ B ⟶ C, ((box a b o).ι ▷ B) ≫ d = f ∧ (cube a b ◁ p) ≫ d = g := by
  obtain ⟨q,u,v⟩ := boxLift lo hi ((pre p).app C) (curry ((β_ _ _).hom ≫ f))
    (curry ((β_ _ _).hom ≫ g)) (by
      apply uncurry_injective
      rw [uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
      exact congrArg ((β_ _ _).hom ≫ ·) e)
  have h := congrArg uncurry u
  have k := congrArg uncurry v
  rw [uncurry_natural_left,uncurry_curry] at h
  rw [uncurry_pre_app,uncurry_curry] at k
  exact ⟨(β_ _ _).hom ≫ uncurry q,congrArg ((β_ _ _).hom ≫ ·) h,
    congrArg ((β_ _ _).hom ≫ ·) k⟩

namespace Horn
variable (W : Rows B z (Visible o))

def composeAt (h : Admissible a b s) (i : tick z a = 0) (j : tick z b = 1)
    (d : Cut o a b s) : Entry B z b m :=
  if e : tick z d.j = 0 then W.get (d.rhs h) e j d.right
  else fun x => row z.1 (d.rhs h)
    (W.get (d.lhs h) i ((show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ e) d.left x)

lemma visible (h : Admissible a b s) i j (d : Cut o a b s) (v : Visible o s) x :
    composeAt W h i j d x = W.get h i j v x := by
  have u (k : Index m) : s k = part s a d.j k ∪ part s d.j b k := by
    rw [← part_join s ((h.2 0).2.2 (d.mem 0)).1 ((h.2 0).2.2 (d.mem 0)).2]
    exact (Set.inter_eq_self_of_subset_left (h.2 k).2.2).symm
  unfold composeAt
  split
  · exact (W.before (d.lhs h) (d.rhs h) h u i _ j v d.right x).symm
  · exact (W.after (d.lhs h) (d.rhs h) h u i _ j v d.left x).symm

lemma ordered (h : Admissible a b s) i j (d e : Cut o a b s) (l : d.j ≤ e.j) x :
    composeAt W h i j d x = composeAt W h i j e x := by
  have mid := part_ok h.1 d.mem e.mem l
  have v : Visible o (part s d.j e.j) := by
    obtain ⟨y,ne,w⟩ := d.right
    exact ⟨y,ne,fun k q => w k ⟨q.1,q.2.1,q.2.2.trans ((h.2 0).2.2 (e.mem 0)).2⟩⟩
  have L := part_join s ((h.2 0).2.2 (d.mem 0)).1 l
  have R := part_join s l ((h.2 0).2.2 (e.mem 0)).2
  have ord : tick z d.j ≤ tick z e.j := (stdSimplex.objEquiv z.2).toOrderHom.monotone l
  have one : ∀ t : Fin 2, t ≠ 0 → t = 1 := by decide
  unfold composeAt
  split_ifs with q w w
  · exact W.before mid (e.rhs h) (d.rhs h) R q w j d.right e.right x
  · dsimp only
    rw [W.after mid (e.rhs h) (d.rhs h) R q (one _ w) j d.right v,
      W.before (d.lhs h) mid (e.lhs h) L i q (one _ w) e.left v]
  · exact (q (le_antisymm (ord.trans_eq w) (Fin.zero_le _))).elim
  · dsimp only
    rw [W.after (d.lhs h) mid (e.lhs h) L i (one _ q) (one _ w) e.left d.left]
    exact z.1.comp _ _ _ _ _ _ _ mid (e.rhs h) (d.rhs h) R _

lemma unique (h : Admissible a b s) i j (d e : Cut o a b s) x :
    composeAt W h i j d x = composeAt W h i j e x :=
  (le_total d.j e.j).elim (fun l => ordered W h i j d e l x)
    (fun l => (ordered W h i j e d l x).symm)

lemma natural (h : Admissible a b s) i j (d : Cut o a b s) (f : l ⟶ m)
    (e : Cut o a b (s ∘ f.toOrderHom)) x :
    composeAt W (preFlag h f) i j e (B.map f.op x) =
      (z.1.ob b).val.map f.op (composeAt W h i j d x) := by
  rw [unique W _ i j e (d.restrict f)]
  unfold composeAt
  by_cases u : tick z d.j = 0
  · rw [dite_eq_left (show tick z (d.restrict f).j = 0 from u),dite_eq_left u]
    exact W.nat (d.rhs h) u j d.right f (d.restrict f).right _
  · rw [dite_eq_right (show tick z (d.restrict f).j ≠ 0 from u),dite_eq_right u]
    have k := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ u
    exact (congrArg (row z.1 ((d.restrict f).rhs (preFlag h f)))
      (W.nat (d.lhs h) i k d.left f (d.restrict f).left x)).trans
      (row_nat _ (d.rhs h) f _ _)

variable (p : A ⟶ B) (U : Full A z)
  (agree : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v x,
    W.get h i j v (p.app _ x) = U.get h i j trivial x)

include agree in
lemma prescribed (h : Admissible a b s) i j (d : Cut o a b s) x :
    composeAt W h i j d (p.app _ x) = U.get h i j trivial x := by
  have u (k : Index m) : s k = part s a d.j k ∪ part s d.j b k := by
    rw [← part_join s ((h.2 0).2.2 (d.mem 0)).1 ((h.2 0).2.2 (d.mem 0)).2]
    exact (Set.inter_eq_self_of_subset_left (h.2 k).2.2).symm
  unfold composeAt
  split
  · rw [agree]
    exact (U.before (d.lhs h) (d.rhs h) h u i _ j trivial trivial x).symm
  · dsimp only
    rw [agree]
    exact (U.after (d.lhs h) (d.rhs h) h u i _ j trivial trivial x).symm

variable (lo : 0 < o) (hi : o < Fin.last n.len)

include agree lo hi in
lemma pair [Mono p] (a b : Index n) (i : tick z a = 0) (j : tick z b = 1) :
    ∃ q : cube a b ⊗ B ⟶ (z.1.ob b).val,
      (cube a b ◁ p) ≫ q = fullMap U i j ∧
      ∀ {m} {s : Flag n m} (h : Admissible a b s) (d : Cut o a b s) x,
        q.app (op m) (⟨⟨s,h⟩⟩,x) = composeAt W h i j d x := by
  by_cases e : a ≠ 0 ∨ b ≠ Fin.last n.len
  · let q : cube a b ⊗ B ⟶ (z.1.ob b).val :=
      { app := fun _ => ↾fun x => W.get x.1.down.property i j
          (shortVisible lo hi x.1.down.property e) x.2
        naturality := by
          intro k l f
          ext x
          exact W.nat x.1.down.property i j (shortVisible lo hi x.1.down.property e)
            f.unop (shortVisible lo hi (preFlag x.1.down.property f.unop) e) x.2 }
    refine ⟨q,?_,fun h d x => (visible W h i j d (shortVisible lo hi h e) x).symm⟩
    ext k x
    exact agree x.1.down.property i j (shortVisible lo hi x.1.down.property e) x.2
  push Not at e
  obtain ⟨rfl,rfl⟩ := e
  have : (z.1.ob (Fin.last n.len)).val.KanComplex := (z.1.ob _).property
  let D {m} (x : (box.{u} 0 (Fin.last n.len) o : SSet).obj (op m)) :=
    (hasCut lo hi x.val.down.property (.inr (.inr x.property))).some
  let f : (box 0 (Fin.last n.len) o : SSet) ⊗ B ⟶ (z.1.ob (Fin.last n.len)).val :=
    { app := fun _ => ↾fun x => composeAt W x.1.val.down.property i j (D x.1) x.2
      naturality := by
        intro k l g
        ext x
        exact natural W x.1.val.down.property i j (D x.1) g.unop
          (D ((box 0 (Fin.last n.len) o : SSet).map g x.1)) x.2 }
  obtain ⟨q,w,t⟩ := relativeBox lo hi p f (fullMap U i j) (by
    ext k x
    exact prescribed W p U agree x.1.val.down.property i j (D x.1) x.2)
  refine ⟨q,t,?_⟩
  intro m s h d x
  have known : LongHom.Known 0 (Fin.last n.len) o s := by
    by_cases l : d.j = 0
    · have v := d.right
      rw [l,show part s 0 (Fin.last n.len) = s from
        funext fun k => Set.inter_eq_self_of_subset_left (h.2 k).2.2] at v
      exact ((supplied_visible h v).resolve_left (not_not.mpr rfl)).resolve_left (not_not.mpr rfl)
    by_cases r : d.j = Fin.last n.len
    · have v := d.left
      rw [r,show part s 0 (Fin.last n.len) = s from
        funext fun k => Set.inter_eq_self_of_subset_left (h.2 k).2.2] at v
      exact ((supplied_visible h v).resolve_left (not_not.mpr rfl)).resolve_left (not_not.mpr rfl)
    exact ⟨d.j,lt_of_le_of_ne (Fin.zero_le _) (Ne.symm l),lt_of_le_of_ne (Fin.le_last _) r,.inl d.mem⟩
  let y : (box.{u} 0 (Fin.last n.len) o : SSet).obj (op m) := ⟨⟨⟨s,h⟩⟩,known⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app w (op m))
    (show ((box 0 (Fin.last n.len) o : SSet) ⊗ B).obj (op m) from (y,x))).trans
    (unique W h i j (D y) d x)

include agree lo hi in
lemma assemble [Mono p] :
    ∃ R : Full B z, R.pre p = U ∧
      ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v,
        R.get h i j trivial = W.get h i j v := by
  choose q base cut using pair W p U agree lo hi
  let act {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s)
      (i : tick z a = 0) (j : tick z b = 1) : Entry B z b m :=
    fun x => (q a b i j).app (op m) (⟨⟨s,h⟩⟩,x)
  have vis {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v :
      act h i j = W.get h i j v := by
    funext x
    exact (cut a b i j h (atStart h v) x).trans (visible W h i j _ v x)
  refine ⟨⟨fun h i j _ => act h i j,?_,?_,?_⟩,?_,fun h i j v => vis h i j v⟩
  · intro a b m s h i j _ l f _ x
    exact NatTrans.naturality_apply (q a b i j) f.op
      (show (cube a b ⊗ B).obj (op m) from (⟨⟨s,h⟩⟩,x))
  · intro a b c m s t r h g d u i j k _ _ x
    by_cases e : a = b
    · subst b
      have er : r = t := by
        funext l
        rw [u,singletonFlag h l,Set.union_eq_self_of_subset_left
          (Set.singleton_subset_iff.mpr (g.2 l).1)]
      subst r
      rfl
    obtain ⟨rfl,rfl⟩ := parts_of_union h g u
    have l := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 e
    have w := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 (by intro eq; subst c; simp [j] at k)
    let v : Cut o a c r := ⟨b,fun y => ((h.2 y).2.1).1,
      shortVisible lo hi h (.inr (w.trans_le (Fin.le_last _)).ne),
      shortVisible lo hi g (.inl (lt_of_le_of_lt (Fin.zero_le _) l).ne')⟩
    refine (cut a c i k d v x).trans ?_
    rw [composeAt,dite_eq_left (show tick z v.j = 0 from j),vis g j k v.right]
  · intro a b c m s t r h g d u i j k _ _ x
    by_cases e : b = c
    · subst c
      have er : r = s := by
        funext l
        rw [u,singletonFlag g l,Set.union_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr (h.2 l).2.1)]
      subst r
      exact (z.1.unit _ _ _ g (singletonFlag g) _).symm
    obtain ⟨rfl,rfl⟩ := parts_of_union h g u
    have l := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 (by intro eq; subst b; simp [i] at j)
    have w := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 e
    let v : Cut o a c r := ⟨b,fun y => ((h.2 y).2.1).1,
      shortVisible lo hi h (.inr (w.trans_le (Fin.le_last _)).ne),
      shortVisible lo hi g (.inl (lt_of_le_of_lt (Fin.zero_le _) l).ne')⟩
    refine (cut a c i k d v x).trans ?_
    have ne : tick z v.j ≠ 0 := by change tick z b ≠ 0; simp [j]
    rw [composeAt,dite_eq_right ne,vis h i j v.left]
  · apply Rows.ext
    intro a b m s h i j _
    funext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (base a b i j) (op m))
      (show (cube a b ⊗ A).obj (op m) from (⟨⟨s,h⟩⟩,x))

end Horn

namespace Horn

/-- Only endomorphisms of the indexing ordinal are needed to read a horn.
Every simplex in it factors through one of these endomorphisms. -/
structure Data (B : SSet.{u}) (z : Frame.{u} n) (o : Index n) where
  read : ∀ f : n ⟶ n, Missing o f → Full B (face z f)
  compat : ∀ (f g : n ⟶ n) (v : Missing o f) (w : Missing o g), f ≫ g = f →
    (⟨_,read f v⟩ : Piece B n) = res ⟨_,read g w⟩ f

variable (D : Data B z o)

def readAt (h : Admissible a b s) i j {f : n ⟶ n} (v : Missing o f) (u : Fixes f s) :=
  (D.read f v).get h (sameTick u h i j).1 (sameTick u h i j).2 trivial

lemma coherent (h : Admissible a b s) i j {f g : n ⟶ n} (v : Missing o f) (w : Missing o g)
    (u : Fixes f s) (k : Fixes g s) (e : f ≫ g = f) :
    HEq (readAt D h i j v u) (readAt D h i j w k) := by
  have a0 := u 0 _ (h.2 0).1
  have b1 := u 0 _ (h.2 0).2.1
  obtain ⟨r,t⟩ := sameTick k h i j
  have r' : tick (face z g) (f.toOrderHom a) = 0 := a0.symm ▸ r
  have t' : tick (face z g) (f.toOrderHom b) = 1 := b1.symm ▸ t
  exact (piece_get (D.compat f g v w e) h h rfl rfl rfl _ _ r' t').trans
    (piece_get (U := ⟨_,D.read g w⟩) rfl (admissible_image f h) h a0 b1
      (fix_image u) r' t' r t)

lemma existsValue (h : Admissible a b s) (i : tick z a = 0) (j : tick z b = 1)
    (v : Visible o s) : ∃ y : Entry B z b m,
      ∀ (f : n ⟶ n) (w : Missing o f) (u : Fixes f s), HEq y (readAt D h i j w u) := by
  obtain ⟨f,w,u,k⟩ := adapted h v
  obtain ⟨y,r⟩ := transportEntry (B := B) (m := m) (obFix z h u) (readAt D h i j w u)
  exact ⟨y,fun g d l => r.trans (coherent D h i j w d u l (k g l))⟩

def entry (h : Admissible a b s) i j v := (existsValue D h i j v).choose

lemma entry_eq (h : Admissible a b s) i j v {f : n ⟶ n} w (u : Fixes f s) :
    HEq (entry D h i j v) (readAt D h i j w u) :=
  (existsValue D h i j v).choose_spec f w u

def rows : Rows B z (Visible o) where
  get h i j v := entry D h i j v
  nat h i j v _ f w := by
    obtain ⟨g,d,u,_⟩ := adapted h v
    apply transferNat (B := B) f (obFix z h u) (entry_eq D h i j v d u)
      (entry_eq D (preFlag h f) i j w d (fun k => u _))
    exact (D.read g d).nat h _ _ trivial f trivial
  before {a b c m s t r} h g d E i j k v w := by
    obtain ⟨f,y,u,_⟩ := adapted d v
    have ut : Fixes f t := fun x l hl => u x l (by rw [E]; exact Or.inr hl)
    have eq := funext ((D.read f y).before h g d E (sameTick u d i k).1
      (sameTick ut g j k).1 (sameTick u d i k).2 trivial trivial)
    exact congrFun (eq_of_heq ((entry_eq D d i k v y u).trans
      ((heq_of_eq eq).trans (entry_eq D g j k w y ut).symm)))
  after {a b c m s t r} h g d E i j k v w := by
    obtain ⟨f,y,u,_⟩ := adapted d v
    have us : Fixes f s := fun x l hl => u x l (by rw [E]; exact Or.inl hl)
    have ut : Fixes f t := fun x l hl => u x l (by rw [E]; exact Or.inr hl)
    apply transferComp (B := B) (obFix z h us) (obFix z d u)
      (entry_eq D h i j w y us)
      (row_congr (X := z.1) (admissible_image f g) g rfl (ut 0 _ (g.2 0).1)
        (ut 0 _ (g.2 0).2.1) (fix_image ut)).symm (entry_eq D d i k v y u)
    exact (D.read f y).after h g d E (sameTick u d i k).1 (sameTick us h i j).2
      (sameTick u d i k).2 trivial trivial

lemma rows_pre (p : A ⟶ B) (U : Full A z)
    (w : ∀ f v, (D.read f v).pre p = restrict U f)
    (h : Admissible a b s) i j v x :
    (rows D).get h i j v (p.app _ x) = U.get h i j trivial x := by
  obtain ⟨f,d,u,_⟩ := adapted h v
  obtain ⟨i',j'⟩ := sameTick u h i j
  have e : HEq (fun x => entry D h i j v (p.app _ x))
      (((D.read f d).pre p).get h i' j' trivial) :=
    preEq (m := m) p (obFix z h u) (entry_eq D h i j v d u)
  rw [w] at e
  have eq := piece_get (U := ⟨z,U⟩) rfl (admissible_image f h) h
    (u 0 _ (h.2 0).1) (u 0 _ (h.2 0).2.1) (fix_image u) i' j' i j
  exact congrFun (eq_of_heq (e.trans eq)) x

lemma lift (lo : 0 < o) (hi : o < Fin.last n.len) (p : A ⟶ B) [Mono p]
    (H : (horn n.len o : SSet) ⟶ total B) (U : Full A z)
    (sq : CommSq H (horn n.len o).ι (project p)
      (SSet.yonedaEquiv.symm (show (total A).obj (op n) from ⟨z,U⟩))) :
    sq.HasLift := by
  let V (f : n ⟶ n) (d : Missing o f) : Piece B n := H.app _ (inHorn f d)
  have base (f : n ⟶ n) (d : Missing o f) :
      (⟨_,(V f d).2.pre p⟩ : Piece A n) = ⟨_,restrict U f⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op n)) (inHorn f d)
  choose R hr using fun f d => place (V f d) (congrArg (fun t : Piece A n => t.1) (base f d))
  let data : Data B z o :=
    { read := R
      compat := by
        intro f g v w e
        rw [hr,hr]
        have eq : (horn.{u+1} n.len o : SSet).map f.op (inHorn g w) = inHorn f v :=
          Subtype.ext (congrArg stdSimplex.objEquiv.symm e)
        exact (congrArg (fun x => H.app _ x) eq.symm).trans
          (NatTrans.naturality_apply H f.op (inHorn g w)) }
  have preR (f : n ⟶ n) d : (data.read f d).pre p = restrict U f := by
    have e := base f d
    rw [← hr] at e
    exact (Sigma.mk.inj e).2.eq
  obtain ⟨T,preT,onT⟩ := assemble (rows data) p U (rows_pre data p U preR) lo hi
  refine ⟨⟨SSet.yonedaEquiv.symm (show (total B).obj (op n) from ⟨z,T⟩),?_,?_⟩⟩
  · ext l x
    let f : l.unop ⟶ n := stdSimplex.objEquiv x.val
    have miss : ∃ j, j ≠ o ∧ ∀ y, f.toOrderHom y ≠ j := by
      have hx := x.property
      rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall,not_forall] at hx
      obtain ⟨j,hj⟩ := hx
      exact ⟨j,fun h => hj (Or.inr h),fun y h => hj (Or.inl ⟨y,h⟩)⟩
    obtain ⟨g,w,k⟩ := coverRange f miss
    have ex : (horn.{u+1} n.len o : SSet).map f.op (inHorn g w) = x := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      ext : 2
      exact funext k
    have ev : H.app _ x = res ⟨_,data.read g w⟩ f := by
      change H.app _ x = res ⟨_,R g w⟩ f
      rw [hr]
      exact (congrArg (fun t => H.app l t) ex.symm).trans
        (NatTrans.naturality_apply H f.op (inHorn g w))
    change res ⟨z,T⟩ f = H.app _ x
    rw [ev]
    have gf : f ≫ g = f := by ext : 2; exact funext k
    apply piece_ext
    · change Shape.map f.op z = Shape.map f.op (Shape.map g.op z)
      exact (congrArg (fun t : l.unop ⟶ n => Shape.map t.op z) gf.symm).trans (ConcreteCategory.congr_hom (Shape.map_comp g.op f.op) z)
    intro a b m s h i j i' j'
    have fix : Fixes g (imageFlag f s) := by
      rintro _ _ ⟨y,_,rfl⟩
      exact k y
    have v : Visible o (imageFlag f s) := by
      obtain ⟨y,ne,r⟩ := miss
      exact ⟨y,ne,by rintro _ ⟨t,_,ht⟩; exact r t ht⟩
    exact (heq_of_eq (onT (admissible_image f h) i j v)).trans
      (entry_eq data (admissible_image f h) i j v w fix)
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk z) preT

end Horn

theorem inner_project (p : A ⟶ B) [Mono p] : InnerFibration (project p) := by
  constructor
  rintro _ _ _ ⟨i,lo,hi⟩
  constructor
  intro H b sq
  obtain ⟨⟨z,U⟩,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  exact Horn.lift lo hi p H U sq


open Pointwise Mot.MappingUniversal Mot.MappingCore
namespace Interval
open Pointwise.Prism
abbrev I := (Δ[1] : SSet.{u})

lemma join (x y : C _⦋2⦌) (e : C.δ 1 x = C.δ 1 y) :
    ∃ q : I ⊗ I ⟶ C, piece 0 ≫ q = SSet.yonedaEquiv.symm x ∧
      piece 1 ≫ q = SSet.yonedaEquiv.symm y := by
  let r (t : C _⦋2⦌) : 𝟙_ SSet ⟶ Comparison.Tri C :=
    curry ((ρ_ _).hom ≫ SSet.yonedaEquiv.symm t)
  let a : Fin 2 → (𝟙_ SSet ⟶ Comparison.Tri C) := ![r x,r y]
  have h : Square.coherent a := by
    change r x ≫ edgeRestriction C 1 = r y ≫ edgeRestriction C 1
    apply uncurry_injective
    unfold edgeRestriction r
    rw [uncurry_pre_app,uncurry_pre_app,uncurry_curry,uncurry_curry]
    exact congrArg ((ρ_ _).hom ≫ ·) (show stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm x =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm y by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,e])
  have w (i : Fin 2) : piece i ≫ (ρ_ _).inv ≫ Square.join a h =
      (ρ_ _).inv ≫ uncurry (a i) :=
    congrArg ((ρ_ _).inv ≫ ·) (Square.joinPiece a h i)
  refine ⟨_,(w 0).trans ?_,(w 1).trans ?_⟩
  · change (ρ_ _).inv ≫ uncurry (r x) = _
    unfold r; rw [uncurry_curry,Iso.inv_hom_id_assoc]
  · change (ρ_ _).inv ≫ uncurry (r y) = _
    unfold r; rw [uncurry_curry,Iso.inv_hom_id_assoc]

def tri (g : I ⊗ I ⟶ C) (i : Fin 2) := SSet.yonedaEquiv (piece i ≫ g)

lemma face (g : I ⊗ I ⟶ C) (i : Fin 2) (k : Fin 3) (j : I ⟶ I ⊗ I)
    (hj : stdSimplex.δ k ≫ piece i = j) :
    C.δ k (tri g i) = SSet.yonedaEquiv (j ≫ g) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,tri,Equiv.symm_apply_apply,
    Equiv.symm_apply_apply,← Category.assoc,hj]

lemma bottom (g : I ⊗ I ⟶ C) :
    C.δ 2 (tri g 0) = SSet.yonedaEquiv (endpoint I 0 ≫ g) := by
  apply face
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
lemma top (g : I ⊗ I ⟶ C) :
    C.δ 0 (tri g 1) = SSet.yonedaEquiv (endpoint I 1 ≫ g) := by
  apply face
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
lemma left (g : I ⊗ I ⟶ C) :
    C.δ 2 (tri g 1) = SSet.yonedaEquiv (atEnd 0 I ≫ g) := by
  apply face
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
lemma right (g : I ⊗ I ⟶ C) :
    C.δ 0 (tri g 0) = SSet.yonedaEquiv (atEnd 1 I ≫ g) := by
  apply face
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
lemma diag (g : I ⊗ I ⟶ C) : C.δ 1 (tri g 0) = C.δ 1 (tri g 1) := by
  rw [face g 0 1 _ rfl,face g 1 1 _ rfl]
  congr 2
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide


lemma degenerate (d : I ⟶ E) (i : Fin 2) :
    SSet.yonedaEquiv (atEnd i I ≫ fst I I ≫ d) =
      E.σ 0 (E.δ i.rev (SSet.yonedaEquiv d)) := by
  have eq : SSet.yonedaEquiv (atEnd i I.{u} ≫ fst I I) =
      I.σ 0 (I.δ i.rev (SSet.yonedaEquiv (𝟙 I))) := by
    apply stdSimplex.objEquiv.injective
    fin_cases i <;> decide
  rw [← Category.assoc,SSet.yonedaEquiv_comp,eq,σ_naturality_apply,δ_naturality_apply,
    ← SSet.yonedaEquiv_comp,Category.id_comp]

lemma liftSquare [E.Quasicategory] [C.Quasicategory] (p : E ⟶ C) [InnerFibration p]
    (d : I ⟶ E) (g : I ⊗ I ⟶ C) (i : Fin 2) (e : d ≫ p = endpoint I i ≫ g)
    (side : ∀ j, atEnd j I ≫ g = atEnd j I ≫ fst I I ≫ d ≫ p) :
    ∃ q : I ⊗ I ⟶ E, endpoint I i ≫ q = d ∧ q ≫ p = g ∧
      ∀ j, atEnd j I ≫ q = atEnd j I ≫ fst I I ≫ d := by
  have side' (j : Fin 2) : SSet.yonedaEquiv (atEnd j I ≫ g) =
      p.app _ (E.σ 0 (E.δ j.rev (SSet.yonedaEquiv d))) := by
    rw [side,← degenerate,← SSet.yonedaEquiv_comp,Category.assoc,Category.assoc]
  have l := (left g).trans (side' 0)
  have r := (right g).trans (side' 1)
  let a := SSet.yonedaEquiv d
  let L := E.σ 0 (E.δ 1 a)
  let R := E.σ 0 (E.δ 0 a)
  have lift : ∃ x y : E _⦋2⦌, E.δ 1 x = E.δ 1 y ∧ E.δ 2 y = L ∧ E.δ 0 x = R ∧
      p.app _ x = tri g 0 ∧ p.app _ y = tri g 1 ∧
      (i = 0 → E.δ 2 x = a) ∧ (i = 1 → E.δ 0 y = a) := by
    have w : p.app _ a = SSet.yonedaEquiv (endpoint I i ≫ g) := by
      rw [← e,SSet.yonedaEquiv_comp]
    have hL : E.δ 0 L = E.δ 1 a := δ_comp_σ_self_apply 0 _
    have hR : E.δ 1 R = E.δ 0 a := δ_comp_σ_succ_apply 0 _
    fin_cases i
    · obtain ⟨x,u,v,t⟩ := lift21 p (tri g 0) R a hR r.symm (w.trans (bottom g).symm)
      obtain ⟨y,s,k,f⟩ := relativeTwo p L (E.δ 1 x) (goodConstant _ _)
        (by rw [← show E.δ 1 (E.δ 2 x) = E.δ 1 (E.δ 1 x) from
              δ_comp_δ_apply (i := 1) (j := 1) (by decide) x,v]
            exact (δ_comp_σ_succ_apply 0 _).symm)
        (tri g 1) l (by rw [δ_naturality_apply,t,diag])
      exact ⟨x,y,k.symm,s,u,t,f,fun _ => v,by simp⟩
    · obtain ⟨y,u,v,t⟩ := lift21 p (tri g 1) a L hL.symm (w.trans (top g).symm) l.symm
      obtain ⟨x,s,k,f⟩ := relativeRight p R (E.δ 1 y) (goodConstant _ _)
        (by rw [show E.δ 0 (E.δ 1 y) = E.δ 0 (E.δ 0 y) from
              δ_comp_δ_apply (i := 0) (j := 0) (by decide) y,u]
            exact (δ_comp_σ_self_apply 0 _).symm)
        (tri g 0) r (by rw [δ_naturality_apply,t,diag])
      exact ⟨x,y,k,v,s,f,t,by simp,fun _ => u⟩
  obtain ⟨x,y,h,hl,hr,hx,hy,h₀,h₁⟩ := lift
  obtain ⟨q,qx,qy⟩ := join x y h
  have u : tri q 0 = x := by rw [tri,qx,Equiv.apply_symm_apply]
  have v : tri q 1 = y := by rw [tri,qy,Equiv.apply_symm_apply]
  refine ⟨q,?_,?_,?_⟩
  · apply SSet.yonedaEquiv.injective
    fin_cases i
    · erw [← bottom,u,h₀ rfl]
    · erw [← top,v,h₁ rfl]
  · apply square_ext <;> apply SSet.yonedaEquiv.injective <;>
      rw [← Category.assoc,SSet.yonedaEquiv_comp]
    · exact (congrArg (p.app _) u).trans hx
    · exact (congrArg (p.app _) v).trans hy
  · intro j
    apply SSet.yonedaEquiv.injective
    fin_cases j
    · erw [← left,v,hl]
      exact (degenerate d 0).symm
    · erw [← right,u,hr]
      exact (degenerate d 1).symm

end Interval

open GeoVolumeTwo.MotMappingLimits.Interval

lemma prismLift [E.Quasicategory] [C.Quasicategory] (p : E ⟶ C) [InnerFibration p]
    (j : A ⟶ B) [Mono j] (i : Fin 2) (d : B ⊗ I ⟶ E)
    (h : A ⊗ (I ⊗ I) ⟶ E) (g : B ⊗ (I ⊗ I) ⟶ C)
    (start : (A ◁ endpoint I i) ≫ h = (j ▷ I) ≫ d)
    (base : (B ◁ endpoint I i) ≫ g = d ≫ p)
    (agree : h ≫ p = (j ▷ (I ⊗ I)) ≫ g)
    (hs : ∀ k, (A ◁ atEnd k I) ≫ h =
      (A ◁ atEnd k I) ≫ (A ◁ fst I I) ≫ (j ▷ I) ≫ d)
    (gs : ∀ k, (B ◁ atEnd k I) ≫ g =
      (B ◁ atEnd k I) ≫ (B ◁ fst I I) ≫ d ≫ p) :
    ∃ t : B ⊗ (I ⊗ I) ⟶ E, (B ◁ endpoint I i) ≫ t = d ∧
      (j ▷ (I ⊗ I)) ≫ t = h ∧ t ≫ p = g := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom j p
  have : InnerFibration q.π := innerFibration_pullbackObjObjπ q
  have : InnerFibration q.fst := ⟨MorphismProperty.of_isPullback q.isPullback.flip
    (mem_innerFibrations ((pre j).app C))⟩
  have : ((internalHom.obj (op A)).obj E).Quasicategory := inferInstanceAs ((ihom A).obj E).Quasicategory
  have : ((internalHom.obj (op B)).obj E).Quasicategory := inferInstanceAs ((ihom B).obj E).Quasicategory
  let π : (ihom B).obj E ⟶ q.pt := q.π
  have : InnerFibration π := innerFibration_pullbackObjObjπ q
  have pf : π ≫ q.fst = (pre j).app E := q.π_fst
  have ps : π ≫ q.snd = (ihom B).map p := q.π_snd
  have : q.pt.Quasicategory := quasicategory_of_innerFibration q.fst
  have w : curry h ≫ (ihom A).map p = curry g ≫ (pre j).app C := by
    apply uncurry_injective
    rw [uncurry_natural_right,uncurry_pre_app,uncurry_curry,uncurry_curry,agree]
  let b := q.isPullback.lift (curry h) (curry g) w
  have f : b ≫ q.fst = curry h := q.isPullback.lift_fst _ _ _
  have s : b ≫ q.snd = curry g := q.isPullback.lift_snd _ _ _
  have e : curry d ≫ π = endpoint I i ≫ b := by
    apply q.hom_ext
    · rw [Category.assoc,pf,Category.assoc,f]
      change curry d ≫ (pre j).app E = endpoint I i ≫ curry h
      apply uncurry_injective
      rw [uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry,start]
    · rw [Category.assoc,ps,Category.assoc,s]
      change curry d ≫ (ihom B).map p = endpoint I i ≫ curry g
      apply uncurry_injective
      rw [uncurry_natural_right,uncurry_curry,uncurry_natural_left,uncurry_curry,base]
  obtain ⟨t,u,v,_⟩ := liftSquare π (curry d) b i e (by
    intro k
    apply q.hom_ext
    · simp only [Category.assoc,f]
      rw [pf]
      change atEnd k I ≫ curry h = atEnd k I ≫ fst I I ≫ curry d ≫ (pre j).app E
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_natural_left,
        uncurry_pre_app,uncurry_curry,hs]
    · simp only [Category.assoc,s]
      rw [ps]
      change atEnd k I ≫ curry g = atEnd k I ≫ fst I I ≫ curry d ≫ (ihom B).map p
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_natural_left,
        uncurry_natural_right,uncurry_curry,gs])
  refine ⟨uncurry t,by rw [← uncurry_natural_left,u,uncurry_curry],?_,?_⟩
  · have a : t ≫ (pre j).app E = curry h := by
      rw [← f,← v,Category.assoc,pf]; rfl
    rw [← uncurry_pre_app,a,uncurry_curry]
  · have a : t ≫ (ihom B).map p = curry g := by
      rw [← s,← v,Category.assoc,ps]; rfl
    rw [← uncurry_natural_right,a,uncurry_curry]

lemma totalQuasi (A : SSet.{u}) : (total A).Quasicategory := by
  let Z : SSet.{u} := (⊥ : A.Subcomplex)
  have qi : (Δ[1] : SSet.{u+1}).Quasicategory := by
    let e := stdSimplex.isoNerve.{u+1} (1 : ℕ)
    have : InnerFibration e.hom := ⟨innerFibrations.of_isIso _⟩
    exact quasicategory_of_innerFibration e.hom
  have : Spaces.{u}.Quasicategory := spaces.1
  have : Shape.{u}.Quasicategory := productQuasi
  let f : total Z ⟶ Shape.{u} := { app := fun _ => ↾fun x => x.1 }
  have inj (m) : Function.Injective (f.app m) := by
    intro x y e
    apply piece_ext e
    intro a b k s h i j i' j'
    obtain ⟨z,x⟩ := x
    obtain ⟨w,y⟩ := y
    change z = w at e
    subst w
    apply heq_of_eq
    funext t
    exact False.elim t.property
  let g : Shape.{u} ⟶ total Z :=
    { app := fun _ => ↾fun z => ⟨z,{
        get := fun _ _ _ _ x => False.elim x.property
        nat := fun _ _ _ _ _ _ _ x => False.elim x.property
        before := fun _ _ _ _ _ _ _ _ _ x => False.elim x.property
        after := fun _ _ _ _ _ _ _ _ _ x => False.elim x.property }⟩
      naturality := by intro k l a; ext x; apply inj l; rfl }
  have : IsIso f := ⟨g,by ext k x; apply inj k; rfl,rfl⟩
  have : InnerFibration f := ⟨innerFibrations.of_isIso _⟩
  have : (total Z).Quasicategory := quasicategory_of_innerFibration f
  have := inner_project (⊥ : A.Subcomplex).ι
  exact quasicategory_of_innerFibration (project (⊥ : A.Subcomplex).ι)

namespace External
variable {K P R : SSet.{u+1}} {F : K ⟶ Spaces.{u}}
def arrange (K P : SSet.{u+1}) :
    (K ⊗ P) ⊗ (I ⊗ I) ⟶ Cell K (P ⊗ I) where
  app _ := ↾fun x => (x.1.1,x.2.1,x.1.2,x.2.2)
  naturality := by intros; rfl

def restore (K P : SSet.{u+1}) :
    Cell K (P ⊗ I) ⟶ (K ⊗ P) ⊗ (I ⊗ I) where
  app _ := ↾fun x => ((x.1,x.2.2.1),x.2.1,x.2.2.2)
  naturality := by intros; rfl

def start (K P : SSet.{u+1}) : (K ⊗ P) ⊗ I ⟶ Cell K P where
  app _ := ↾fun x => (x.1.1,x.2,x.1.2)
  naturality := by intros; rfl

lemma fixedEnds (S : Sections F (P ⊗ I) A) (j i : Fin 2) :
    ((K ⊗ P) ◁ atEnd j I) ≫ arrange K P ≫ Decoration.encode S =
      ((K ⊗ P) ◁ atEnd j I) ≫ ((K ⊗ P) ◁ fst I I) ≫ start K P ≫
        Decoration.encode (S.change (endpoint P i)) := by
  ext k x
  apply piece_ext
  · rfl
  intro a b m s h l r l' r'
  change j = 0 at l
  change j = 1 at r
  exact (Fin.zero_ne_one (l.symm.trans r)).elim

theorem relative (p : A ⟶ B) [Mono p] (j : R ⟶ P) [Mono j] (i : Fin 2)
    (S : Sections F (P ⊗ I) A) (T : Sections F P B) (U : Sections F (R ⊗ I) B)
    (a : T.pre p = S.change (endpoint P i)) (b : U.pre p = S.change (j ▷ I))
    (c : U.change (endpoint R i) = T.change j) :
    ∃ V : Sections F (P ⊗ I) B, V.pre p = S ∧ V.change (endpoint P i) = T ∧
      V.change (j ▷ I) = U := by
  have := totalQuasi A
  have := totalQuasi B
  have := inner_project p
  have mj : Mono (K ◁ j) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    change (x.1,j.app m x.2) = (y.1,j.app m y.2) at e
    have eq := congrArg Prod.fst e
    exact Prod.ext eq
      ((mono_iff_injective (j.app m)).mp inferInstance (congrArg Prod.snd e))
  obtain ⟨q,d,h,g⟩ := prismLift (project p) (K ◁ j) i
    (start K P ≫ Decoration.encode T)
    (arrange K R ≫ Decoration.encode U)
    (arrange K P ≫ Decoration.encode S)
    (congrArg (fun W => start K R ≫ Decoration.encode W) c)
    (congrArg (fun W => start K P ≫ Decoration.encode W) a.symm)
    (congrArg (fun W => arrange K R ≫ Decoration.encode W) b)
    (fun k => by rw [fixedEnds U k i,c]; rfl)
    (fun k => by rw [fixedEnds S k i,← a]; rfl)
  obtain ⟨V,v,w⟩ := Decoration.decode S p (restore K P ≫ q) (by rw [Category.assoc,g]; rfl)
  refine ⟨V,v,Decoration.faithful ?_,Decoration.faithful ?_⟩
  · change (K ◁ (I ◁ endpoint P i)) ≫ Decoration.encode V = _
    rw [w]
    let r : Cell K P ⟶ (K ⊗ P) ⊗ I :=
      { app := fun _ => ↾fun x => ((x.1,x.2.2),x.2.1)
        naturality := by intros; rfl }
    exact congrArg (r ≫ ·) d
  · change (K ◁ (I ◁ (j ▷ I))) ≫ Decoration.encode V = _
    rw [w]
    exact congrArg (restore K R ≫ ·) h

end External

namespace External
variable {K P R : SSet.{u+1}} {F : K ⟶ Spaces.{u}}

lemma change_comp (T : Sections F P B) {Q : SSet.{u+1}} (f : R ⟶ P) (g : Q ⟶ R) :
    (T.change f).change g = T.change (g ≫ f) := rfl

lemma pre_change (T : Sections F P B) (f : R ⟶ P) (p : A ⟶ B) :
    (T.change f).pre p = (T.pre p).change f := rfl

lemma move (p : A ⟶ B) [Mono p] (j : R ⟶ P) [Mono j]
    (S : Sections F P A) (T : Sections F R B) (w : T.pre p = S.change j)
    (H : P ⊗ I ⟶ P) (fix : (j ▷ I) ≫ H = fst _ _ ≫ j) (i k : Fin 2)
    (h : ∃ V : Sections F P B, V.pre p = S.change (endpoint P i ≫ H) ∧ V.change j = T) :
    ∃ V : Sections F P B, V.pre p = S.change (endpoint P k ≫ H) ∧ V.change j = T := by
  obtain ⟨V,v,t⟩ := h
  obtain ⟨Q,q,_,e⟩ := relative p j i (S.change H) V (T.change (fst _ _)) v
    (by rw [pre_change,w,change_comp,change_comp,fix]) (by rw [t]; rfl)
  refine ⟨Q.change (endpoint P k),by rw [pre_change,q]; rfl,?_⟩
  change (Q.change (j ▷ I)).change (endpoint R k) = T
  rw [e]
  rfl

variable {d : ℕ}

def interpolate (f g : ⦋d⦌ ⟶ ⦋d⦌) (le : ∀ i, f.toOrderHom i ≤ g.toOrderHom i) :
    (Δ[d] : SSet.{u}) ⊗ I ⟶ Δ[d] where
  app m := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if stdSimplex.asOrderHom z.2 i = 0 then f.toOrderHom (stdSimplex.asOrderHom z.1 i)
      else g.toOrderHom (stdSimplex.asOrderHom z.1 i),by
      intro i j h
      have a := (stdSimplex.asOrderHom z.1).monotone h
      have b := (stdSimplex.asOrderHom z.2).monotone h
      dsimp only
      split_ifs with x y y
      · exact f.toOrderHom.monotone a
      · exact (le _).trans (g.toOrderHom.monotone a)
      · exact (x (le_antisymm (b.trans_eq y) (Fin.zero_le _))).elim
      · exact g.toOrderHom.monotone a⟩)
  naturality := by intros; rfl

lemma interpolate_start (f g : ⦋d⦌ ⟶ ⦋d⦌) le :
    endpoint _ 0 ≫ interpolate.{u} f g le = stdSimplex.map f := by
  ext m x
  apply stdSimplex.objEquiv.injective
  ext : 2
  funext i
  rfl

lemma interpolate_end (f g : ⦋d⦌ ⟶ ⦋d⦌) le :
    endpoint _ 1 ≫ interpolate.{u} f g le = stdSimplex.map g := by
  ext m x
  apply stdSimplex.objEquiv.injective
  ext : 2
  funext i
  rfl

lemma interpolate_fix (f g : ⦋d⦌ ⟶ ⦋d⦌) le (s : Finset (Fin (d+1)))
    (hf : ∀ i ∈ s, f.toOrderHom i = i) (hg : ∀ i ∈ s, g.toOrderHom i = i) :
    ((stdSimplex.face s).ι ▷ I) ≫ interpolate.{u} f g le =
      fst _ _ ≫ (stdSimplex.face s).ι := by
  ext m x
  apply stdSimplex.objEquiv.injective
  ext : 2
  funext i
  have h := (stdSimplex.mem_face_iff s x.1.val).mp x.1.property i
  change (if stdSimplex.asOrderHom x.2 i = 0 then f.toOrderHom (stdSimplex.asOrderHom x.1.val i)
    else g.toOrderHom (stdSimplex.asOrderHom x.1.val i)) = stdSimplex.asOrderHom x.1.val i
  erw [hf _ h,hg _ h,ite_self]; rfl

theorem extendFace (p : A ⟶ B) [Mono p] (s : Finset (Fin (d+1))) (ne : s.Nonempty)
    (S : Sections F Δ[d] A) (T : Sections F (stdSimplex.face s) B)
    (w : T.pre p = S.change (stdSimplex.face s).ι) :
    ∃ V : Sections F Δ[d] B, V.pre p = S ∧ V.change (stdSimplex.face s).ι = T := by
  obtain ⟨f,hf,v⟩ := MotMappingEnriched.Resolution.Cylinder.retract_set
    (n := ⦋d⦌) (↑s : Set (Fin (d+1))) (by simpa using ne)
  let j := (stdSimplex.face.{u+1} s).ι
  let r : Δ[d] ⟶ (stdSimplex.face.{u+1} s : SSet) :=
    { app := fun m => ↾fun x => ⟨(stdSimplex.map f).app m x,
        (stdSimplex.mem_face_iff s _).mpr fun i => v ⟨stdSimplex.asOrderHom x i,rfl⟩⟩
      naturality := by intro a b l; ext x; rfl }
  have jr : j ≫ r = 𝟙 _ := by
    ext k x
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext : 2
    funext i
    exact hf _ ((stdSimplex.mem_face_iff s x.val).mp x.property i)
  let g := SimplexCategory.Hom.mk (f.toOrderHom ⊔ OrderHom.id)
  have hg (i) (h : i ∈ s) : g.toOrderHom i = i := by
    change f.toOrderHom i ⊔ i = i
    rw [hf _ h,sup_idem]
  have a := fun i => (show f.toOrderHom i ≤ g.toOrderHom i from le_sup_left)
  have b := fun i => (show i ≤ g.toOrderHom i from le_sup_right)
  have t : ∃ V : Sections F Δ[d] B, V.pre p = S.change (endpoint _ 0 ≫ interpolate f g a) ∧
      V.change j = T := by
    rw [interpolate_start]
    refine ⟨T.change r,by rw [pre_change,w]; rfl,by rw [change_comp,jr]; rfl⟩
  have u := move p j S T w _ (interpolate_fix f g a s hf hg) 0 1 t
  rw [interpolate_end] at u
  have l := move p j S T w _ (interpolate_fix (𝟙 ⦋d⦌) g b s (fun _ _ => rfl) hg) 1 0
    (by erw [interpolate_end]; exact u)
  erw [interpolate_start,CategoryTheory.Functor.map_id] at l
  exact l
end External

namespace Mixed

variable {K P R Q : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {Y : SSet.{u}}

def X (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) (Y : SSet.{u}) : SSet.{u+1} where
  obj m := Sections F P (stdSimplex.obj m.unop ⊗ Y)
  map f := ↾fun S => S.pre (stdSimplex.map f.unop ▷ Y)
  map_id := by
    intro m
    ext S
    rw [unop_id,CategoryTheory.Functor.map_id]
    rfl
  map_comp := by
    intro m l n f g
    ext S
    rw [unop_comp,CategoryTheory.Functor.map_comp]
    rfl

def res (j : R ⟶ P) : X F P Y ⟶ X F R Y where
  app _ := ↾fun S => S.change j
  naturality := by intros; rfl

def realize (S : Sections F P (A ⊗ Y)) : up A ⟶ X F P Y where
  app m := ↾fun x => S.pre (SSet.yonedaEquiv.symm x.down ▷ Y)
  naturality := by
    intro m n f
    ext x
    change S.pre (SSet.yonedaEquiv.symm (A.map f x.down) ▷ Y) =
      (S.pre (SSet.yonedaEquiv.symm x.down ▷ Y)).pre (stdSimplex.map f.unop ▷ Y)
    erw [← yonedaEquiv_symm_naturality_left f.unop x.down]
    rfl

def assemble (q : up A ⟶ X F P Y) : Sections F P (A ⊗ Y) where
  send z _ _ m _ h i j x :=
    (q.app _ ⟨x.1⟩).send z h i j (stdSimplex.objEquiv.symm (𝟙 m),x.2)
  nat z _ _ m _ h i j l f x := by
    have e : q.app _ ⟨A.map f.op x.1⟩ = (q.app _ ⟨x.1⟩).pre (stdSimplex.map f ▷ Y) :=
      NatTrans.naturality_apply q f.op ⟨x.1⟩
    exact (congrArg (fun S : Sections F P (stdSimplex.obj l ⊗ Y) =>
      S.send z (preFlag h f) i j (stdSimplex.objEquiv.symm (𝟙 l),Y.map f.op x.2)) e).trans
      (by
        have k := (q.app _ ⟨x.1⟩).nat z h i j f (stdSimplex.objEquiv.symm (𝟙 m),x.2)
        change (q.app _ ⟨x.1⟩).send z (preFlag h f) i j
          (stdSimplex.objEquiv.symm (𝟙 l ≫ f),Y.map f.op x.2) = _
        change (q.app _ ⟨x.1⟩).send z (preFlag h f) i j
          (stdSimplex.objEquiv.symm (f ≫ 𝟙 m),Y.map f.op x.2) = _ at k
        rw [Category.id_comp]
        rw [Category.comp_id] at k
        exact k)
  reindex z _ f _ _ m _ h i j := by
    have aux {U V : Type u} {Z : Type u} (e : U = V) (r : Z → U) (s : Z → V)
        (w : ∀ x, HEq (r x) (s x)) : HEq r s := by
      cases e; exact heq_of_eq (funext fun x => eq_of_heq (w x))
    have app {U V Z : Type u} (e : U = V) {r : Z → U} {s : Z → V}
        (w : HEq r s) (x : Z) : HEq (r x) (s x) := by cases e; cases w; rfl
    apply aux (congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull F z f _))
    intro x
    exact app (congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull F z f _))
      ((q.app _ ⟨x.1⟩).reindex z f h i j) _
  before z _ _ _ _ _ _ _ h g d u i j k x := (q.app _ ⟨x.1⟩).before z h g d u i j k _
  after z _ _ _ _ _ _ _ h g d u i j k x := (q.app _ ⟨x.1⟩).after z h g d u i j k _

lemma realize_assemble (q : up A ⟶ X F P Y) : realize (assemble q) = q := by
  ext k x
  apply Sections.ext
  intro n z a b m s h i j t
  let f := stdSimplex.objEquiv t.1
  have e : q.app (op m) ⟨A.map f.op x.down⟩ =
      (q.app k x).pre (stdSimplex.map f ▷ Y) := NatTrans.naturality_apply q f.op x
  have w := congrArg (fun S : Sections F P (stdSimplex.obj m ⊗ Y) =>
    S.send z h i j (stdSimplex.objEquiv.symm (𝟙 m),t.2)) e
  change _ = (q.app k x).send z h i j (stdSimplex.objEquiv.symm (𝟙 m ≫ f),t.2) at w
  rw [Category.id_comp,show stdSimplex.objEquiv.{u}.symm f = t.1 from
    stdSimplex.objEquiv.symm_apply_apply t.1] at w
  exact w

lemma assemble_realize (S : Sections F P (A ⊗ Y)) : assemble (realize S) = S := by
  apply Sections.ext
  intro n z a b m s h i j t
  exact congrArg (fun x => S.send z h i j (x,t.2)) (SSet.yonedaEquiv.apply_symm_apply t.1)

lemma realize_pre (S : Sections F P (B ⊗ Y)) (p : A ⟶ B) :
    realize (S.pre (p ▷ Y)) = uliftFunctor.map p ≫ realize S := by
  ext m x
  change S.pre ((SSet.yonedaEquiv.symm x.down ≫ p) ▷ Y) =
    S.pre (SSet.yonedaEquiv.symm (p.app _ x.down) ▷ Y)
  rw [SSet.yonedaEquiv_symm_comp]

lemma realize_change (S : Sections F P (A ⊗ Y)) (j : R ⟶ P) :
    realize (S.change j) = realize S ≫ res j := rfl

def smallD (d : ℕ) : Δ[d] ⟶ up (Δ[d] : SSet.{u}) where
  app _ := ↾fun x => ⟨⟨x.down⟩⟩
  naturality := by intros; rfl

def bigD (d : ℕ) : up (Δ[d] : SSet.{u}) ⟶ Δ[d] where
  app _ := ↾fun x => ⟨x.down.down⟩
  naturality := by intros; rfl

def smallBd (d : ℕ) : (∂Δ[d] : SSet) ⟶ up (∂Δ[d] : SSet.{u}) where
  app _ := ↾fun x => ⟨⟨⟨x.val.down⟩,x.property⟩⟩
  naturality := by intros; rfl

def bigBd (d : ℕ) : up (∂Δ[d] : SSet.{u}) ⟶ (∂Δ[d] : SSet) where
  app _ := ↾fun x => ⟨⟨x.down.val.down⟩,x.down.property⟩
  naturality := by intros; rfl

theorem kan (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) (W₀ : SSet.{u}) :
    (X F P W₀).KanComplex := by
  apply (isFibrant_iff _).mpr
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro X₁ X₂ f hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {a _} _ => ?_⟩
  let u : up (horn _ i : SSet.{u}) ⟶ (horn _ i : SSet) :=
    { app := fun _ => ↾fun x => ⟨⟨x.down.val.down⟩,x.down.property⟩
      naturality := by intros; rfl }
  let v : (horn _ i : SSet) ⟶ up (horn _ i : SSet.{u}) :=
    { app := fun _ => ↾fun x => ⟨⟨⟨x.val.down⟩,x.property⟩⟩
      naturality := by intros; rfl }
  obtain ⟨T,e⟩ := Decoration.extend _ ((anodyneExtensions.horn_ι.{u} i).whiskerRight W₀)
    (assemble (u ≫ a))
  refine ⟨⟨smallD _ ≫ realize T,?_,by subsingleton⟩⟩
  change v ≫ uliftFunctor.map (horn _ i).ι ≫ realize T = a
  rw [← realize_pre,e,realize_assemble]
  rfl

lemma liftSmall (p : A ⟶ B) [Mono p] {d : ℕ} (s : Finset (Fin (d+1))) (ne : s.Nonempty) :
    HasLiftingProperty (uliftFunctor.{u+1,u}.map p) (res (F := F) (Y := Y) (stdSimplex.face s).ι) := by
  constructor
  intro a b sq
  have : Mono (p ▷ Y) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y h
    change (p.app m x.1,x.2) = (p.app m y.1,y.2) at h
    have e := congrArg Prod.snd h
    exact Prod.ext ((mono_iff_injective (p.app m)).mp inferInstance (congrArg Prod.fst h)) e
  obtain ⟨V,f,g⟩ := External.extendFace (p ▷ Y) s ne (assemble a) (assemble b)
    (Function.LeftInverse.injective (show Function.LeftInverse assemble realize from
      fun _ => assemble_realize _) (by rw [realize_pre,realize_change,realize_assemble,
        realize_assemble,sq.w]))
  exact ⟨⟨realize V,by rw [← realize_pre,f,realize_assemble],
    by rw [← realize_change,g,realize_assemble]⟩⟩

theorem trivialFace {d : ℕ} (s : Finset (Fin (d+1))) (ne : s.Nonempty) :
    Trivial (res (F := F) (Y := Y) (stdSimplex.face s).ι) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  have := liftSmall (F := F) (Y := Y) (SSet.boundary n).ι s ne
  have w : CommSq (bigBd n ≫ a) (uliftFunctor.{u+1,u}.map (SSet.boundary n).ι)
      (res (stdSimplex.face s).ι) (bigD n ≫ b) := by
    constructor
    rw [Category.assoc,sq.w]
    rfl
  refine ⟨⟨smallD n ≫ w.lift,?_,by rw [Category.assoc,w.fac_right]; rfl⟩⟩
  change smallBd n ≫ uliftFunctor.{u+1,u}.map (SSet.boundary n).ι ≫ w.lift = _
  rw [w.fac_left]
  rfl

variable {d : ℕ}
abbrev Faces (d : ℕ) := Finset (Fin (d+1))
def star (s : Faces d) : (Δ[d] : SSet.{u}).Subcomplex where
  obj _ := {x | ∃ j, j ∉ s ∧ ∀ i, stdSimplex.asOrderHom x i ≠ j}
  map f := by
    rintro x ⟨j,h,k⟩
    exact ⟨j,h,fun i => k (f.unop.toOrderHom i)⟩

lemma star_le {s t : Faces d} (h : s ⊆ t) : star.{u} t ≤ star s := by
  rintro m x ⟨j,e,k⟩
  exact ⟨j,fun v => e (h v),k⟩

lemma star_bd (s : Faces d) : star.{u} s ≤ SSet.boundary d := by
  rintro m x ⟨j,_,k⟩
  exact (mem_boundary_iff_notMem_range _).mpr ⟨j,by rintro ⟨i,e⟩; exact k i e⟩

open External
lemma movePair (p : A ⟶ B) [Mono p] (j : R ⟶ P) [Mono j]
    (S : Sections F P A) (T : Sections F R B) (w : T.pre p = S.change j)
    (H : P ⊗ I ⟶ P) (G : R ⊗ I ⟶ R) (fix : (j ▷ I) ≫ H = G ≫ j) (i k : Fin 2)
    (h : ∃ V : Sections F P B, V.pre p = S.change (endpoint P i ≫ H) ∧
      V.change j = T.change (endpoint R i ≫ G)) :
    ∃ V : Sections F P B, V.pre p = S.change (endpoint P k ≫ H) ∧
      V.change j = T.change (endpoint R k ≫ G) := by
  obtain ⟨V,v,t⟩ := h
  obtain ⟨Q,q,_,e⟩ := External.relative p j i (S.change H) V (T.change G) v
    (by rw [pre_change,w,change_comp,change_comp,fix]) t.symm
  refine ⟨Q.change (endpoint P k),by rw [pre_change,q]; rfl,?_⟩
  change (Q.change (j ▷ I)).change (endpoint R k) = T.change _
  rw [e]
  rfl

def slide (i : Fin (d+1)) (b : Bool) : (Δ[d] : SSet.{u}) ⊗ I ⟶ Δ[d] :=
  interpolate (if b then 𝟙 _ else SimplexCategory.const _ _ i)
    (SimplexCategory.Hom.mk (OrderHom.id ⊔ OrderHom.const _ i))
    (by intro k; cases b; exact le_sup_right; exact le_sup_left)

def slideIn (s : Faces d) (i : Fin (d+1)) (hi : i ∈ s) (b : Bool) :
    (star.{u} s : SSet) ⊗ I ⟶ (star s : SSet) :=
  Subcomplex.lift (((star s).ι ▷ I) ≫ slide i b) (by
    rintro m _ ⟨x,rfl⟩
    obtain ⟨j,h,k⟩ := x.1.property
    refine ⟨j,h,fun t => ?_⟩
    have ne : i ≠ j := by rintro rfl; exact h hi
    let l := stdSimplex.asOrderHom x.1.val t
    change (if stdSimplex.asOrderHom x.2 t = 0 then
      (if b then (𝟙 ⦋d⦌ : ⦋d⦌.Hom ⦋d⦌) else SimplexCategory.const _ _ i).toOrderHom l
      else l ⊔ i) ≠ j
    split_ifs
    · exact k t
    · exact ne
    · rcases le_total l i with e|e
      · rw [sup_eq_right.mpr e]; exact ne
      · rw [sup_eq_left.mpr e]; exact k t)

lemma extendStar (p : A ⟶ B) [Mono p] (s : Faces d) (ne : s.Nonempty)
    (pr : s ≠ Finset.univ) (S : Sections F Δ[d] A) (T : Sections F (star s) B)
    (w : T.pre p = S.change (star s).ι) :
    ∃ V : Sections F Δ[d] B, V.pre p = S ∧ V.change (star s).ι = T := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj⟩ := not_forall.mp (mt Finset.eq_univ_of_forall pr)
  let r : Δ[d] ⟶ (star.{u+1} s : SSet) :=
    { app := fun _ => ↾fun _ => ⟨stdSimplex.const d i _,j,hj,fun _ e => hj (e ▸ hi)⟩
      naturality := by intros; rfl }
  have a := movePair p _ S T w (slide i false) (slideIn s i hi false) rfl 0 1
    ⟨T.change r,by rw [pre_change,w]; rfl,rfl⟩
  have b := movePair p _ S T w (slide i true) (slideIn s i hi true) rfl 1 0 a
  have e : endpoint _ 0 ≫ slide.{u+1} i true = 𝟙 _ := by
    unfold slide
    rw [interpolate_start]
    exact CategoryTheory.Functor.map_id _ _
  have k : endpoint _ 0 ≫ slideIn.{u+1} s i hi true = 𝟙 _ := by
    rw [← cancel_mono (star s).ι]
    exact congrArg ((star s).ι ≫ ·) e
  rw [e,k] at b
  exact b

theorem trivialStar (s : Faces d) (ne : s.Nonempty) (pr : s ≠ Finset.univ) :
    Trivial (res (F := F) (Y := Y) (star s).ι) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  let p := (SSet.boundary.{u} n).ι
  let f := bigBd n ≫ a
  let g := bigD n ≫ b
  have w : f ≫ res (star s).ι = uliftFunctor.map p ≫ g := by
    unfold f
    rw [Category.assoc,sq.w]
    rfl
  have : Mono (p ▷ Y) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y h
    change (p.app m x.1,x.2) = (p.app m y.1,y.2) at h
    have e := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) e
  obtain ⟨V,u,v⟩ := extendStar (p ▷ Y) s ne pr (assemble f) (assemble g)
    (Function.LeftInverse.injective (show Function.LeftInverse assemble realize from
      fun _ => assemble_realize _) (by rw [realize_pre,realize_change,realize_assemble,
        realize_assemble,w]))
  refine ⟨⟨smallD n ≫ realize V,?_,?_⟩⟩
  · change smallBd n ≫ uliftFunctor.map p ≫ realize V = _
    rw [← realize_pre,u,realize_assemble]
    rfl
  · rw [Category.assoc,← realize_change,v,realize_assemble]
    rfl

/-- A family of prescriptions on internal cells. The smaller the internal
face, the larger the external subcomplex on which values are specified. -/
structure System (F : K ⟶ Spaces.{u}) (Y : SSet.{u}) (Z : SSet.{u+1}) (d : ℕ) where
  support : ∀ {m}, Z.obj m → Faces d
  proper : ∀ {m} (x : Z.obj m), support x ≠ Finset.univ
  nonempty : ∀ {m} (x : Z.obj m), (support x).Nonempty
  cell : Faces d → Z.Subcomplex
  mem : ∀ {m} (x : Z.obj m) (s), x ∈ (cell s).obj m ↔ support x ⊆ s
  rule : ∀ s, s ≠ Finset.univ → ((cell s : SSet) ⟶ X F (star s) Y)
  compat : ∀ s t (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (h : s ⊆ t)
    {m} (x : Z.obj m) v w,
    (res (F := F) (Y := Y) (Subcomplex.homOfLE (star_le h))).app m
      ((rule s hs).app m ⟨x,v⟩) = (rule t ht).app m ⟨x,w⟩

namespace System
variable {Z : SSet.{u+1}} (D : System F Y Z d)

def Good {T : Z.Subcomplex} (a : (T : SSet) ⟶ X F Δ[d] Y) : Prop :=
  ∀ {m} (x : Z.obj m) (v : x ∈ T.obj m) s (pr : s ≠ Finset.univ) (w : x ∈ (D.cell s).obj m),
    (res (star s).ι).app m (a.app m ⟨x,v⟩) = (D.rule s pr).app m ⟨x,w⟩

open Subcomplex

noncomputable def missing (U : Z.Subcomplex) : Finset (Faces d) := by
  classical
  exact Finset.univ.filter fun s => s ≠ Finset.univ ∧ ¬ D.cell s ≤ U

lemma finish (T : Z.Subcomplex) (a : (T : SSet) ⟶ X F Δ[d] Y) (ha : D.Good a) :
    ∃ b : Z ⟶ X F Δ[d] Y, T.ι ≫ b = a ∧
      ∀ {m} (x : Z.obj m) s (pr : s ≠ Finset.univ) (w : x ∈ (D.cell s).obj m),
        (res (star s).ι).app m (b.app m x) = (D.rule s pr).app m ⟨x,w⟩ := by
  classical
  have memM (U : Z.Subcomplex) (s) : s ∈ D.missing U ↔ s ≠ Finset.univ ∧ ¬ D.cell s ≤ U :=
    by simp [missing]
  by_cases e : (D.missing T).Nonempty
  · obtain ⟨s,h,min⟩ := Finset.exists_min_image (D.missing T) Finset.card e
    obtain ⟨pr,nle⟩ := (memM T s).mp h
    have ne : s.Nonempty := by
      by_contra he
      apply nle
      intro m x v
      exact (he ((D.nonempty x).mono ((D.mem x s).mp v))).elim
    have prior {m} (x : Z.obj m) (v : x ∈ (D.cell s).obj m) (w : x ∉ T.obj m) :
        D.support x = s := by
      have t : D.support x ∈ D.missing T :=
        (memM T _).mpr ⟨D.proper x,fun l => w (l _ ((D.mem x _).mpr (Finset.Subset.refl _)))⟩
      exact Finset.eq_of_subset_of_card_le ((D.mem x _).mp v) (min _ t)
    let sq : BicartSq (T ⊓ D.cell s) T (D.cell s) (T ⊔ D.cell s) := ⟨rfl,rfl⟩
    let po := sq.isPushout
    have := trivialStar (F := F) (Y := Y) s ne pr (Subcomplex.homOfLE sq.le₁₃)
      (show Mono _ by infer_instance)
    have w : CommSq (Subcomplex.homOfLE sq.le₁₂ ≫ a) (Subcomplex.homOfLE sq.le₁₃)
        (res (star s).ι) (D.rule s pr) := by
      constructor
      ext m x
      exact ha x.val x.property.1 s pr x.property.2
    let b := po.desc a w.lift w.fac_left.symm
    have left : Subcomplex.homOfLE sq.le₂₄ ≫ b = a := po.inl_desc _ _ _
    have right : Subcomplex.homOfLE sq.le₃₄ ≫ b = w.lift := po.inr_desc _ _ _
    have hb : D.Good (T := T ⊔ D.cell s) b := by
      intro m x v t ht y
      by_cases u : x ∈ T.obj m
      · have eq : b.app m ⟨x,v⟩ = a.app m ⟨x,u⟩ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app left m) ⟨x,u⟩
        rw [eq]
        exact ha x u t ht y
      have z : x ∈ (D.cell s).obj m := Or.resolve_left v u
      have l : s ⊆ t := (prior x z u) ▸ (D.mem x _).mp y
      have eq : (res (star s).ι).app m (b.app m ⟨x,v⟩) = (D.rule s pr).app m ⟨x,z⟩ :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (show (Subcomplex.homOfLE sq.le₃₄ ≫ b) ≫ res (star s).ι =
            D.rule s pr by rw [right,w.fac_right]) m) ⟨x,z⟩
      exact (congrArg ((res (F := F) (Y := Y) (Subcomplex.homOfLE (star_le l))).app m) eq).trans
        (D.compat s t pr ht l x z y)
    have lt : (D.missing (T ⊔ D.cell s)).card < (D.missing T).card := by
      apply Finset.card_lt_card
      constructor
      · intro t ht
        obtain ⟨r,k⟩ := (memM _ _).mp ht
        exact (memM _ _).mpr ⟨r,fun u => k (u.trans le_sup_left)⟩
      · intro u
        exact ((memM _ _).mp (u h)).2 le_sup_right
    obtain ⟨c,f,g⟩ := finish (T ⊔ D.cell s) b hb
    exact ⟨c,show Subcomplex.homOfLE sq.le₂₄ ≫ (T ⊔ D.cell s).ι ≫ c = a by rw [f,left],g⟩
  · have all (m) (x : Z.obj m) : x ∈ T.obj m := by
      by_contra w
      exact e ⟨D.support x,(memM _ _).mpr ⟨D.proper x,fun l =>
        w (l _ ((D.mem x _).mpr (Finset.Subset.refl _)))⟩⟩
    let b : Z ⟶ (T : SSet) :=
      { app := fun m => ↾fun x => ⟨x,all m x⟩
        naturality := by intros; rfl }
    exact ⟨b ≫ a,rfl,fun x => ha x _⟩
termination_by (D.missing T).card
end System

open MotMappingEnriched

def read (q : X F P Y |>.obj (op m)) (z : At K P n)
    (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1) (x : Y.obj (op m)) :=
  q.send z h i j (stdSimplex.objEquiv.symm (𝟙 m),x)

lemma read_nat (q : (X F P Y).obj (op m)) (z : At K P n)
    (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1) (f : l ⟶ m) x :
    read ((X F P Y).map f.op q) z (preFlag h f) i j (Y.map f.op x) =
      (obj F z b).val.map f.op (read q z h i j x) := by
  have k := q.nat z h i j f (stdSimplex.objEquiv.symm (𝟙 m),x)
  change q.send z (preFlag h f) i j (stdSimplex.objEquiv.symm (𝟙 l ≫ f),Y.map f.op x) = _
  change q.send z (preFlag h f) i j (stdSimplex.objEquiv.symm (f ≫ 𝟙 m),Y.map f.op x) = _ at k
  rw [Category.id_comp]
  rw [Category.comp_id] at k
  exact k

def sample (g : P ⊗ up A ⟶ X F P Y) : Sections F P (A ⊗ Y) where
  send z _ _ _ _ h i j x := read (g.app _ (stamp z h i,⟨x.1⟩)) z h i j x.2
  nat z _ _ m _ h i j l f x := by
    rw [stamp_nat]
    let v : (P ⊗ up A).obj (op m) := (stamp z h i,⟨x.1⟩)
    change read (g.app _ ((P ⊗ up A).map f.op v)) z (preFlag h f) i j (Y.map f.op x.2) = _
    rw [NatTrans.naturality_apply,read_nat]
  reindex z _ f _ _ m _ h i j := by
    have aux {U V : Type u} {Z : Type u} (e : U = V) (r : Z → U) (s : Z → V)
        (w : ∀ x, HEq (r x) (s x)) : HEq r s := by
      cases e; exact heq_of_eq (funext fun x => eq_of_heq (w x))
    apply aux (congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull F z f _))
    intro x
    rw [stamp_pre]
    let q := g.app _ (stamp z (admissible_image f h) i,⟨x.1⟩)
    have app {U V Z : Type u} (e : U = V) {r : Z → U} {s : Z → V}
        (w : HEq r s) (x : Z) : HEq (r x) (s x) := by cases e; cases w; rfl
    exact app (congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull F z f _))
      (q.reindex z f h i j) (stdSimplex.objEquiv.symm (𝟙 m),x.2)
  before z _ _ _ _ _ _ _ h g' d u i j k x := by
    rw [stamp,(last_union _ h g' d u i).1 j]
    exact (g.app _ (stamp z g' j,⟨x.1⟩)).before z h g' d u i j k _
  after z _ _ _ _ _ _ _ h g' d u i j k x := by
    rw [stamp,(last_union _ h g' d u i).2 j]
    exact (g.app _ (stamp z h i,⟨x.1⟩)).after z h g' d u i j k _

def param (q : Q.obj (op m)) : up (stdSimplex.obj m : SSet.{u}) ⟶ Q :=
  bigD _ ≫ SSet.yonedaEquiv.symm q

def twist (g : P ⊗ Q ⟶ X F Coend.pt Y) : Q ⟶ X F P Y where
  app _ := ↾fun q => sample ((P ◁ param q) ≫ g ≫ res (toUnit P))
  naturality := by
    intro m l f
    ext q
    apply Sections.ext
    intro n z a b k s h i j x
    have e : (param (Q.map f q)).app _ ⟨x.1⟩ =
        (param q).app _ ⟨(stdSimplex.map f.unop).app _ x.1⟩ := by
      unfold param
      erw [← SSet.yonedaEquiv_symm_naturality_left f.unop q]
      rfl
    exact congrArg (fun v => read ((g ≫ res (toUnit P)).app _ (stamp z h i,v)) z h i j x.2) e

lemma twist_pre (g : P ⊗ Q ⟶ X F Coend.pt Y) (j : R ⟶ Q) :
    j ≫ twist g = twist ((P ◁ j) ≫ g) := by
  ext m q
  change sample ((P ◁ param (j.app m q)) ≫ g ≫ res (toUnit P)) = _
  unfold param
  rw [← SSet.yonedaEquiv_symm_comp]
  rfl

lemma twist_change (g : P ⊗ Q ⟶ X F Coend.pt Y) (j : R ⟶ P) :
    twist g ≫ res j = twist ((j ▷ Q) ≫ g) := by
  ext m q
  apply Sections.ext
  intro n z a b k s h i l x
  exact congrArg (fun v => read ((g ≫ res (toUnit R)).app _
    (v,(param q).app _ ⟨x.1⟩)) z h i l x.2)
    (NatTrans.naturality_apply j (lastLower (label z) h i).op z.2.2).symm

def pick (g : Q ⟶ X F P Y) (j : Q ⟶ P) : Sections F Q Y :=
  (sample (A := 𝟙_ SSet) (fst _ _ ≫ g ≫ res j)).pre (λ_ _).inv

def constant (Q : SSet.{u+1}) (S : Sections F P Y) : Q ⟶ X F P Y where
  app _ := ↾fun _ => S.pre (snd _ _)
  naturality := by intros; rfl

lemma pick_pre (g : Q ⟶ X F P Y) (j : Q ⟶ P) (l : R ⟶ Q) :
    (pick g j).change l = pick (l ≫ g) (l ≫ j) := by
  apply Sections.ext
  intro n z a b m s h i k x
  exact congrArg (fun v => read ((g ≫ res (l ≫ j)).app _ v) z h i k x)
    (NatTrans.naturality_apply l (lastLower (label z) h i).op z.2.2).symm

lemma pick_change (g : Q ⟶ X F P Y) (j : R ⟶ P) (l : Q ⟶ R) :
    pick (g ≫ res j) l = pick g (l ≫ j) := rfl

lemma twist_fst (g : P ⟶ X F Coend.pt Y) :
    twist (fst P Q ≫ g) = constant Q (pick g (toUnit P)) := rfl

lemma twist_snd (g : Q ⟶ X F Coend.pt Y) :
    twist (snd P Q ≫ g) = g ≫ res (toUnit P) := by
  ext m q
  apply Sections.ext
  intro n z a b k s h i j x
  let f := stdSimplex.objEquiv x.1
  have e : (param q).app _ ⟨x.1⟩ = Q.map f.op q := rfl
  change read ((g ≫ res (toUnit P)).app _ ((param q).app _ ⟨x.1⟩)) z h i j x.2 = _
  rw [e,NatTrans.naturality_apply]
  change ((g ≫ res (toUnit P)).app m q).send z h i j
    (stdSimplex.objEquiv.symm (𝟙 k ≫ f),x.2) = _
  rw [Category.id_comp,show stdSimplex.objEquiv.{u}.symm f = x.1 from
    stdSimplex.objEquiv.symm_apply_apply x.1]
  rfl

lemma pick_twist (g : P ⊗ Q ⟶ X F Coend.pt Y) (j : Q ⟶ P) :
    pick (twist g) j = pick (CartesianMonoidalCategory.lift j (𝟙 Q) ≫ g) (toUnit Q) := by
  apply Sections.ext
  intro n z a b m s h i k x
  have e : stamp (baseChange j z) h i = j.app _ (stamp z h i) :=
    (NatTrans.naturality_apply j (lastLower (label z) h i).op z.2.2).symm
  have w : (param (stamp z h i)).app _ ⟨stdSimplex.objEquiv.symm (𝟙 m)⟩ = stamp z h i :=
    SSet.yonedaEquiv.apply_symm_apply _
  change read ((g ≫ res (toUnit P)).app _
    (stamp (baseChange j z) h i,(param (stamp z h i)).app _ ⟨stdSimplex.objEquiv.symm (𝟙 m)⟩))
    (baseChange j z) h i k x = _
  rw [e,w]
  rfl

variable (F : K ⟶ Spaces.{u}) (hK : Small.{u} K.N) (W : Space.{u})

abbrev L : Space.{u} := ⟨_,rawLimit_kan F hK⟩
abbrev cmp := Limit.compare (Sections.bridge (X := L F hK) (limitLeg F hK)) W

def input : lifted W (L F hK) ⟶ X F Coend.pt W.val where
  app m := ↾fun x => sectionEquiv F hK _ (family W (L F hK) x.down)
  naturality := by
    intro m l f
    ext x
    change sectionEquiv F hK _ (family W (L F hK) ((Mapping W.val (L F hK).val).map f x.down)) = _
    erw [family_natural W (L F hK) x.down f.unop]
    rfl

lemma inputIso : IsIso (input F hK W) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  constructor
  · intro x y e
    exact Resolution.family_inj _ _ _ ((sectionEquiv F hK _).injective e)
  · intro x
    obtain ⟨t,rfl⟩ := (sectionEquiv F hK (stdSimplex.obj m.unop ⊗ W.val)).surjective x
    refine ⟨Resolution.pack W (L F hK) t,?_⟩
    change sectionEquiv F hK _ (family W (L F hK) _) = _
    rw [Resolution.unpack]

variable {F W}
abbrev M (F : K ⟶ Spaces.{u}) (W : Space.{u}) :=
  mappingSpace (Named (fixed K W)) (Named F)

def output (S : Sections F P W.val) : P ⟶ M F W :=
  maps _ _ _ (S.bridge (X := W))

lemma output_inj : Function.Injective (output (P := P) (F := F) (W := W)) := by
  intro S T h
  have e := (maps (fixed K W) F P).injective h
  exact congrArg (fun B : Bridge (fixed K W) F P =>
    (⟨B.send,B.nat,B.reindex,B.before,B.after⟩ : Sections F P W.val)) e

lemma output_surj : Function.Surjective (output (P := P) (F := F) (W := W)) := by
  intro b
  obtain ⟨D,rfl⟩ := (maps (fixed K W) F P).surjective b
  exact ⟨⟨D.send,D.nat,D.reindex,D.before,D.after⟩,rfl⟩

lemma output_pre (S : Sections F P W.val) (j : R ⟶ P) :
    j ≫ output S = output (S.change j) :=
  (maps_change (S.bridge (X := W)) j).symm

def eval (g : Q ⟶ X F P W.val) (j : Q ⟶ P) : Q ⟶ M F W := output (pick g j)

lemma eval_pre (g : Q ⟶ X F P W.val) (j : Q ⟶ P) (l : R ⟶ Q) :
    l ≫ eval g j = eval (l ≫ g) (l ≫ j) := by
  rw [eval,output_pre,pick_pre]; rfl

lemma eval_const (S : Sections F P W.val) (j : Q ⟶ P) :
    eval (constant Q S) j = j ≫ output S := (output_pre S j).symm

lemma eval_input (a : P ⟶ lifted W (L F hK)) :
    eval (a ≫ input F hK W) (toUnit P) = a ≫ cmp F hK W := by
  change _ = a ≫ maps _ _ _ (Limit.precompose _ W)
  rw [← maps_change]
  apply congrArg (maps _ _ _)
  apply Bridge.ext
  intro n z b c m s t i j x
  have e : stamp (baseChange a z) t i = a.app _ (stamp z t i) :=
    (NatTrans.naturality_apply a (lastLower (label z) t i).op z.2.2).symm
  change _ = (limitLeg F hK).send (baseChange (toUnit _) z) t i j
    (run (family W (L F hK) (stamp (baseChange a z) t i).down) x)
  rw [e]
  rfl

lemma System.extend {Z T : SSet.{u+1}} (D : System F Y Z d) (i : T ⟶ Z) [Mono i]
    (a : T ⟶ X F Δ[d] Y)
    (ha : ∀ {m} (x : T.obj m) s (pr : s ≠ Finset.univ)
      (w : i.app m x ∈ (D.cell s).obj m),
      (res (star s).ι).app m (a.app m x) = (D.rule s pr).app m ⟨i.app m x,w⟩) :
    ∃ b : Z ⟶ X F Δ[d] Y, i ≫ b = a ∧
      ∀ {m} (x : Z.obj m) s (pr : s ≠ Finset.univ) (w : x ∈ (D.cell s).obj m),
        (res (star s).ι).app m (b.app m x) = (D.rule s pr).app m ⟨x,w⟩ := by
  let e := asIso (Subcomplex.toRange i)
  obtain ⟨b,h,k⟩ := D.finish (Subcomplex.range i) (e.inv ≫ a) (by
    intro m x v s pr w
    obtain ⟨y,rfl⟩ := v
    change (res (star s).ι).app m ((e.hom ≫ e.inv ≫ a).app m y) = _
    rw [e.hom_inv_id_assoc]
    exact ha y s pr w)
  exact ⟨b,show e.hom ≫ (Subcomplex.range i).ι ≫ b = a by rw [h,e.hom_inv_id_assoc],k⟩

namespace Boundary

abbrev Bd (d : ℕ) := (∂Δ[d] : SSet.{u})
abbrev Z (d : ℕ) := Bd.{u} d ⊗ (I ⊗ I)

def supp {m : SimplexCategoryᵒᵖ} (x : (Bd.{u} d).obj m) : Faces d :=
  Finset.univ.image (stdSimplex.asOrderHom x.val)

lemma proper {m : SimplexCategoryᵒᵖ} (x : (Bd.{u} d).obj m) :
    supp x ≠ Finset.univ := by
  obtain ⟨j,h⟩ := (mem_boundary_iff_notMem_range _).mp x.property
  intro e
  obtain ⟨i,_,v⟩ := Finset.mem_image.mp (show j ∈ supp x by rw [e]; simp)
  exact h ⟨i,v⟩

lemma member {m : SimplexCategoryᵒᵖ} (x : (Bd.{u} d).obj m) (i) :
    stdSimplex.asOrderHom x.val i ∈ supp x := Finset.mem_image_of_mem _ (Finset.mem_univ _)

def cell (s : Faces d) : (Z.{u} d).Subcomplex where
  obj _ := {x | supp x.1 ⊆ s}
  map f := by
    intro x h j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact h (member x.1 (f.unop.toOrderHom i))

/-- At the opposite corners (1,0) and (0,1) the value is respectively
the external and internal coordinate. The other corners give min and max. -/
def blend (x y : Fin (d+1)) (i j : Fin 2) : Fin (d+1) :=
  (if i = 1 then x else min x y) ⊔ (if j = 1 then y else min x y)

lemma blend_mono {x y x' y' : Fin (d+1)} {i j i' j' : Fin 2}
    (a : x ≤ x') (b : y ≤ y') (c : i ≤ i') (e : j ≤ j') :
    blend x y i j ≤ blend x' y' i' j' := by
  unfold blend
  apply sup_le_sup
  · split_ifs <;> first | exact a | exact min_le_min a b | exact (min_le_left _ _).trans a | omega
  · split_ifs <;> first | exact b | exact min_le_min a b | exact (min_le_right _ _).trans b | omega

lemma blend_eq (x y : Fin (d+1)) (i j : Fin 2) :
    blend x y i j = x ∨ blend x y i j = y := by
  unfold blend
  rcases le_total x y with e|e
  · rw [min_eq_left e]; split_ifs <;> simp [sup_eq_right.mpr e]
  · rw [min_eq_right e]; split_ifs <;> simp [sup_eq_left.mpr e]

def mix (s : Faces d) : (star.{u} s : SSet) ⊗ (cell s : SSet) ⟶ Bd d where
  app m := ↾fun x => ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => blend (stdSimplex.asOrderHom x.1.val i) (stdSimplex.asOrderHom x.2.val.1.val i)
      (stdSimplex.asOrderHom x.2.val.2.1 i) (stdSimplex.asOrderHom x.2.val.2.2 i),
      fun _ _ h => blend_mono ((stdSimplex.asOrderHom x.1.val).monotone h)
        ((stdSimplex.asOrderHom x.2.val.1.val).monotone h)
        ((stdSimplex.asOrderHom x.2.val.2.1).monotone h)
        ((stdSimplex.asOrderHom x.2.val.2.2).monotone h)⟩),by
    obtain ⟨k,v,w⟩ := x.1.property
    apply (mem_boundary_iff_notMem_range _).mpr
    refine ⟨k,?_⟩
    rintro ⟨i,e⟩
    rcases blend_eq (stdSimplex.asOrderHom x.1.val i) (stdSimplex.asOrderHom x.2.val.1.val i)
        (stdSimplex.asOrderHom x.2.val.2.1 i) (stdSimplex.asOrderHom x.2.val.2.2 i) with r|r
    · exact w i (r.symm.trans e)
    · exact v ((r.symm.trans e) ▸ x.2.property (member x.2.val.1 i))⟩
  naturality := by intros; rfl

lemma restrict_app {T : SSet.{u+1}} (g : P ⟶ X F Q Y) (l : P ⟶ R)
    (j : T ⟶ Q) (b : R ⟶ X F T Y) (e : g ≫ res j = l ≫ b)
    {m} (x : P.obj m) : (res j).app m (g.app m x) = b.app m (l.app m x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e m) x

lemma mix_compat {s t : Faces d} (h : s ⊆ t)
    (e : cell.{u} s ≤ cell t) :
    (Subcomplex.homOfLE (star_le h) ▷ (cell s : SSet)) ≫ mix s =
      ((star t : SSet) ◁ Subcomplex.homOfLE e) ≫ mix t := by
  ext m x
  apply Subtype.ext
  rfl

def system (a : Bd d ⟶ X F Coend.pt Y) : System F Y (Z d) d where
  support x := supp x.1
  proper x := proper x.1
  nonempty x := ⟨_,member x.1 0⟩
  cell := cell
  mem _ _ := Iff.rfl
  rule s _ := twist (mix s ≫ a)
  compat s t hs ht h m x v w := by
    let j := Subcomplex.homOfLE (star_le.{u+1} h)
    have e : cell.{u+1} s ≤ cell t := fun _ _ hx => Finset.Subset.trans hx h
    let k := Subcomplex.homOfLE e
    have eq : twist (mix s ≫ a) ≫ res j = k ≫ twist (mix t ≫ a) := by
      rw [twist_change,twist_pre,← Category.assoc,← Category.assoc,mix_compat h e]
    exact restrict_app _ k j _ eq ⟨x,v⟩

def corner (A : SSet.{u}) (i : Fin 2) : A ⟶ A ⊗ (I ⊗ I) where
  app _ := ↾fun x => (x,stdSimplex.const 1 i.rev _,stdSimplex.const 1 i _)
  naturality := by intros; rfl

def facePart (s : Faces d) : (Bd.{u} d).Subcomplex where
  obj _ := {x | supp x ⊆ s}
  map f := by
    intro x h j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact h (member x (f.unop.toOrderHom i))

def cornerIn (s : Faces d) (i : Fin 2) : (facePart.{u} s : SSet) ⟶ (cell s : SSet) where
  app m := ↾fun x => ⟨(corner _ i).app m x.val,x.property⟩
  naturality := by intros; rfl

lemma mix_zero (s : Faces d) :
    ((star.{u} s : SSet) ◁ cornerIn s 0) ≫ mix s =
      fst _ _ ≫ Subcomplex.homOfLE (star_bd s) := by
  ext m x
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext : 2
  funext i
  let l := stdSimplex.asOrderHom x.1.val i
  let r := stdSimplex.asOrderHom x.2.val.val i
  change blend l r 1 0 = l
  simp [blend]

lemma mix_one (s : Faces d) :
    ((star.{u} s : SSet) ◁ cornerIn s 1) ≫ mix s =
      snd _ _ ≫ (facePart s).ι := by
  ext m x
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext : 2
  funext i
  let l := stdSimplex.asOrderHom x.1.val i
  let r := stdSimplex.asOrderHom x.2.val.val i
  change blend l r 0 1 = r
  simp [blend]

def corners (A : SSet.{u}) := both (corner A 0) (corner A 1)
lemma mono_corners (A : SSet.{u}) : Mono (corners A) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  have e (x : (A ⊗ (∂Δ[1] : SSet)).obj m) :
      (corners A).app m x = (x.1,stdSimplex.const 1 (MotKan.side x.2).rev _,x.2.val) := by
    have w : x.2.val = stdSimplex.const 1 (MotKan.side x.2) m := by
      apply stdSimplex.ext
      exact side_eq x.2
    rw [w]
    change (if MotKan.side x.2 = 0 then (corner A 0).app m x.1 else (corner A 1).app m x.1) = _
    rcases show MotKan.side x.2 = 0 ∨ MotKan.side x.2 = 1 from
      (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _ with h|h <;>
      rw [h] <;> rfl
  intro x y h
  rw [e,e] at h
  exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).2)

abbrev proj (d : ℕ) : Z.{u} d ⟶ Bd d := fst _ _

lemma corners_ok (a : Bd d ⟶ X F Coend.pt Y) (S : Sections F Δ[d] Y)
    (w : S.change (SSet.boundary d).ι = pick a (toUnit _)) (s : Faces d) :
    ∀ i : Fin 2, (facePart s).ι ≫
      (if i = 0 then constant (Bd d) S else a ≫ res (toUnit Δ[d])) ≫ res (star s).ι =
        cornerIn s i ≫ twist (mix s ≫ a) := by
  intro i
  fin_cases i
  · change _ ≫ constant _ S ≫ _ = cornerIn s 0 ≫ _
    rw [twist_pre,← Category.assoc _ (mix s),mix_zero,Category.assoc _ (Subcomplex.homOfLE _),twist_fst]
    have k := congrArg (fun T => T.change (Subcomplex.homOfLE (star_bd s))) w
    rw [pick_pre] at k
    exact congrArg (constant (facePart s : SSet)) k
  · change _ ≫ (a ≫ res (toUnit Δ[d])) ≫ _ = cornerIn s 1 ≫ _
    rw [twist_pre,← Category.assoc _ (mix s),mix_one,Category.assoc _ (facePart s).ι,twist_snd]
    rfl

lemma interpolateAll (a : Bd d ⟶ X F Coend.pt Y) (S : Sections F Δ[d] Y)
    (w : S.change (SSet.boundary d).ι = pick a (toUnit _)) :
    ∃ G : Z d ⟶ X F Δ[d] Y, corner _ 0 ≫ G = constant (Bd d) S ∧
      corner _ 1 ≫ G = a ≫ res (toUnit _) ∧
      ∀ s : Faces d, s ≠ Finset.univ →
        (cell s).ι ≫ G ≫ res (star s).ι = twist (mix s ≫ a) := by
  have := mono_corners (Bd.{u+1} d)
  let l := constant (Bd d) S
  let r := a ≫ res (toUnit Δ[d])
  obtain ⟨G,k,v⟩ := (system a).extend (corners _) (both l r) (by
    intro m x s pr y
    let i := MotKan.side x.2
    let t : (facePart.{u+1} s : SSet).obj m := ⟨x.1,by
      change supp ((corners _).app m x).1 ⊆ s at y
      change supp (if i = 0 then (corner _ 0).app m x.1 else (corner _ 1).app m x.1).1
        ⊆ s at y
      split at y <;> exact y⟩
    have e : (corners _).app m x = (corner _ i).app m x.1 := by
      change (if i = 0 then (corner _ 0).app m x.1 else (corner _ 1).app m x.1) = _
      rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i with u|u <;> rw [u] <;> rfl
    have b : (both l r).app m x = (if i = 0 then l else r).app m x.1 := by
      change (if i = 0 then l.app m x.1 else r.app m x.1) = _
      split <;> rfl
    have eq : (⟨(corners _).app m x,y⟩ : (cell s : SSet).obj m) = (cornerIn s i).app m t :=
      Subtype.ext e
    change _ = (twist (mix s ≫ a)).app m ⟨_,y⟩
    rw [eq,b]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (corners_ok a S w s i) m) t)
  refine ⟨G,congrArg (ins _ 0 ≫ ·) k,congrArg (ins _ 1 ≫ ·) k,?_⟩
  intro s pr
  ext m x
  exact v x.val s pr x.property

def diagMap (s : Faces d) (pr : s ≠ Finset.univ) :
    (cell.{u} s : SSet) ⟶ (star s : SSet) where
  app _ := ↾fun x => ⟨x.val.1.val,by
    obtain ⟨j,hj⟩ := not_forall.mp (mt Finset.eq_univ_of_forall pr)
    exact ⟨j,hj,fun i e => hj (e ▸ x.property (member x.val.1 i))⟩⟩
  naturality := by intros; rfl

lemma mix_diag (s : Faces d) (pr : s ≠ Finset.univ) :
    CartesianMonoidalCategory.lift (diagMap.{u} s pr) (𝟙 _) ≫ mix s =
      (cell s).ι ≫ proj d := by
  ext m x
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext : 2
  funext i
  let l := stdSimplex.asOrderHom x.val.1.val i
  exact (blend_eq l l (stdSimplex.asOrderHom x.val.2.1 i)
    (stdSimplex.asOrderHom x.val.2.2 i)).elim id id

lemma eval_res (g : Q ⟶ X F P W.val) (j : R ⟶ P) (l : Q ⟶ R) :
    eval (g ≫ res j) l = eval g (l ≫ j) := rfl

lemma eval_twist (g : P ⊗ Q ⟶ X F Coend.pt W.val) (j : Q ⟶ P) :
    eval (twist g) j = eval (CartesianMonoidalCategory.lift j (𝟙 Q) ≫ g) (toUnit _) :=
  congrArg output (pick_twist g j)

lemma cell_ext {T : SSet.{u+1}} {f g : Z d ⟶ T}
    (part : ∀ (s : Faces d), s ≠ Finset.univ → (cell s).ι ≫ f = (cell s).ι ≫ g) : f = g := by
  ext m x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (part (supp x.1) (proper x.1)) m)
    ⟨x,Finset.Subset.refl _⟩

lemma diagonal (a : Bd d ⟶ X F Coend.pt W.val) (G : Z d ⟶ X F Δ[d] W.val)
    (v : ∀ s : Faces d, s ≠ Finset.univ →
      (cell s).ι ≫ G ≫ res (star s).ι = twist (mix s ≫ a)) :
    eval G (proj d ≫ (SSet.boundary d).ι) = proj d ≫ eval a (toUnit _) := by
  apply cell_ext
  intro s pr
  have e : (cell s).ι ≫ proj d ≫ (SSet.boundary d).ι =
      diagMap s pr ≫ (star s).ι := rfl
  have hh := eval_res (W := W) ((cell s).ι ≫ G) (star s).ι (diagMap s pr)
  rw [Category.assoc (cell s).ι G,v s pr,eval_twist,← Category.assoc _ (mix s),mix_diag,
    ← e] at hh
  rw [eval_pre G,← hh,← Category.assoc (cell s).ι (proj d) (eval a _), eval_pre a]
  rfl

end Boundary

def Rel (D : A.Subcomplex) (c : (D : SSet) ⟶ C) (f g : A ⟶ C) : Prop :=
  ∃ H : A ⊗ I ⟶ C, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ (D.ι ▷ I) ≫ H = fst _ _ ≫ c

namespace Rel
variable {D : A.Subcomplex} {c : (D : SSet) ⟶ C} {f g k : A ⟶ C}

lemma start (r : Rel D c f g) : D.ι ≫ f = c := by
  obtain ⟨H,rfl,_,h⟩ := r
  rw [← ι₀_comp_assoc,h,ι₀_fst_assoc]

lemma turn [C.KanComplex] (r : Rel D c f g) (s : Rel D c f k) : Rel D c g k := by
  have e := s.start
  obtain ⟨L,l,u,h⟩ := r
  obtain ⟨K,v,w,t⟩ := s
  obtain ⟨R,a,b,d⟩ := MotKan.moveStart D K L (l.trans v.symm) (by rw [v,e,h])
  exact ⟨R,a.trans u,b.trans w,d.trans t⟩

lemma symm [C.KanComplex] (r : Rel D c f g) : Rel D c g f := by
  apply r.turn
  exact ⟨fst _ _ ≫ f,by rw [ι₀_fst_assoc],by rw [ι₁_fst_assoc],by rw [← r.start]; rfl⟩

lemma trans [C.KanComplex] (r : Rel D c f g) (s : Rel D c g k) : Rel D c f k :=
  r.symm.turn s
end Rel

open Boundary
def firstWay (T : SSet.{u}) : T ⊗ I ⟶ T ⊗ (I ⊗ I) :=
  T ◁ atEnd 1 I

def secondWay (T : SSet.{u}) : T ⊗ I ⟶ T ⊗ (I ⊗ I) :=
  T ◁ endpoint I 1

open Limits in
lemma fillBoth [C.KanComplex] (D : A.Subcomplex) (G : (D : SSet) ⊗ (I ⊗ I) ⟶ C)
    (b : A ⟶ C) (w : corner _ 0 ≫ G = D.ι ≫ b) :
    ∃ L H : A ⊗ I ⟶ C, ι₀ ≫ L = b ∧ ι₁ ≫ L = ι₁ ≫ H ∧
      (D.ι ▷ I) ≫ L = firstWay _ ≫ G ∧ (D.ι ▷ I) ≫ H = secondWay _ ≫ G := by
  obtain ⟨L,l,m,_⟩ := MotKan.prism D (terminal.from C) 0 b (firstWay _ ≫ G)
    (terminal.from _) (by simp) (by simp) w
  have e : endpoint _ 1 ≫ secondWay _ ≫ G = D.ι ≫ ι₁ ≫ L := by
    rw [← ι₁_comp_assoc,m]
    rfl
  obtain ⟨H,r,t,_⟩ := MotKan.prism D (terminal.from C) 1 (ι₁ ≫ L) (secondWay _ ≫ G)
    (terminal.from _) (by simp) (by simp) e
  exact ⟨L,H,l,r.symm,m,t⟩

lemma eval_way (g : Δ[d] ⊗ I ⟶ X F Δ[d] W.val) (G : Z d ⟶ X F Δ[d] W.val)
    (way : Bd d ⊗ I ⟶ Z d) (proj_eq : way ≫ proj d = fst _ _)
    (w : ((SSet.boundary d).ι ▷ I) ≫ g = way ≫ G)
    (c : Bd d ⟶ M F W)
    (e : eval G (proj d ≫ (SSet.boundary d).ι) = proj d ≫ c) :
    Rel (SSet.boundary d) c (eval (ι₀ ≫ g) (𝟙 _)) (eval (ι₁ ≫ g) (𝟙 _)) := by
  refine ⟨eval g (fst _ _),by rw [eval_pre,ι₀_fst],by rw [eval_pre,ι₁_fst],?_⟩
  have t : ((SSet.boundary d).ι ▷ I) ≫ fst Δ[d] I =
      way ≫ proj d ≫ (SSet.boundary d).ι := by rw [← Category.assoc,proj_eq]; rfl
  rw [eval_pre,w,t,← eval_pre,e,← Category.assoc,proj_eq]

def origin (d : ℕ) : Coend.pt.{u} ⟶ (Δ[d] : SSet.{u+1}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

lemma contract (a : Bd d ⟶ X F Coend.pt W.val) (g : Δ[d] ⟶ X F Δ[d] W.val)
    (w : (SSet.boundary d).ι ≫ g = a ≫ res (toUnit _)) :
    Rel (SSet.boundary d) (eval a (toUnit _))
      (eval (g ≫ res (origin d)) (toUnit _)) (eval g (𝟙 _)) := by
  refine ⟨eval (fst _ _ ≫ g) (MotKan.shrink d),?_,?_,?_⟩
  · rw [eval_pre,ι₀_fst_assoc,MotKan.shrink_zero,eval_res,origin,SSet.comp_const]
  · rw [eval_pre,ι₁_fst_assoc,MotKan.shrink_one]
  · have h : ((SSet.boundary d).ι ▷ I) ≫ fst Δ[d] I ≫ g =
        (fst _ _ ≫ a) ≫ res (toUnit _) := by
      rw [Category.assoc]
      exact congrArg (fst (Bd d) I ≫ ·) w
    rw [eval_pre,h,eval_res,eval_pre]
    exact congrArg (eval _) (SemiCartesianMonoidalCategory.toUnit_unique _ _)

lemma compare_sections (a : Bd d ⟶ X F Coend.pt W.val) (S : Sections F Δ[d] W.val)
    (w : S.change (SSet.boundary d).ι = pick a (toUnit _)) :
    ∃ g : Δ[d] ⟶ X F Coend.pt W.val, (SSet.boundary d).ι ≫ g = a ∧
      Rel (SSet.boundary d) (eval a (toUnit _)) (eval g (toUnit _)) (output S) := by
  have := kan F Δ[d] W.val
  have : Spaces.{u}.Quasicategory := spaces.1
  have : (M F W).KanComplex := mappingKan _ _
  obtain ⟨G,h,k,v⟩ := interpolateAll a S w
  have e := Boundary.diagonal (W := W) a G v
  obtain ⟨L,H,l,r,m,t⟩ := fillBoth (SSet.boundary d) G (constant Δ[d] S) h
  have u := eval_way L G _ rfl m _ e
  have z := eval_way H G _ rfl t _ e
  rw [l,r,eval_const,Category.id_comp] at u
  have b : (SSet.boundary d).ι ≫ ι₀ ≫ H = a ≫ res (toUnit _) := by
    rw [← ι₀_comp_assoc,t]
    exact k
  refine ⟨(ι₀ ≫ H) ≫ res (origin d),?_,(contract a _ b).trans (z.trans u.symm)⟩
  rw [← Category.assoc,b]
  rfl

theorem positive (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) (W : Space.{u}) :
    PositiveTest (cmp F h W) := by
  intro n a b e
  obtain ⟨S,rfl⟩ := output_surj (F := F) (W := W) b
  have p := eval_input h a
  have w : S.change (SSet.boundary (n+1)).ι = pick (a ≫ input F h W) (toUnit _) := by
    apply output_inj (W := W)
    rw [← output_pre,← e]
    exact p.symm
  obtain ⟨g,t,r⟩ := compare_sections (W := W) (a ≫ input F h W) S w
  have := inputIso F h W
  let f := g ≫ inv (input F h W)
  have u : f ≫ input F h W = g := by unfold f; simp
  have v := eval_input h f
  rw [u] at v
  rw [p,v] at r
  obtain ⟨H,h₀,h₁,hb⟩ := r
  exact ⟨f,H,by unfold f; rw [← Category.assoc,t]; simp,h₀,h₁,hb⟩

end Mixed

theorem limits : Mot.MappingLimits.Expected.limits.{u} := by
  intro J h F
  apply limitReduction F h (rawLimit_kan F h)
  intro Y
  exact weakOfPositive _ (compare_surjective F h (rawLimit_kan F h) Y) (Mixed.positive F h Y)

end GeoVolumeTwo.MotMappingLimits
