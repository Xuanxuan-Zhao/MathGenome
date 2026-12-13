import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversePreTriangles
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories

/-! Precomposition in the coherent nerve. The degeneracy merging 0 and 1
reads the varying panel. Its crossing labels on 0 → 2 are pulled back
along the fixed map, so union of flags implements composition. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversePreTriangles
open Mot MotCategories MotMappingCore MotCategories.Panels MotCategories.Compare
open MotCategories.Arrows (flat objs)
variable {A B D : InfinityCategory.{u}} {m n l : SimplexCategory}

abbrev restrictCore (A B D : InfinityCategory.{u}) (f : A.val ⟶ B.val) :=
  SSet.uliftFunctor.{u+1,u}.map (MotCategoriesConservative.mapCore ((pre f).app D.val))

def pull (f : A.val ⟶ B.val) (g : Label true B D m) : Label true A D m :=
  ⟨(_ ◁ f) ≫ g.val, fun _ a x => by
    have e := g.property rfl a (f.app _ x)
    change IsIso (SSet.HomotopyCategory.homMk (Edge.mk'
      (g.val.app _ (stdSimplex.objEquiv.symm a,f.app _ (A.val.σ 0 x)))))
    rw [SimplicialObject.σ, NatTrans.naturality_apply]
    exact e⟩

variable (f : A.val ⟶ B.val)
lemma pull_nat (g : Label true B D m) (a : l ⟶ m) :
    pull (A := A) f (reindex a g) = reindex a (pull (A := A) f g) := by
  apply Subtype.ext
  ext k x
  rfl

lemma raw_pull (z : (up (homCore B D)).obj (op n)) :
    raw A D ((restrictCore A B D f).app _ z) = pull (A := A) f (raw B D z) := by
  apply Subtype.ext
  let k : homCore B D ⟶ homCore A D := MotCategoriesConservative.mapCore ((pre f).app D.val)
  change _ ≫ uncurry (SSet.yonedaEquiv.symm (k.app _ z.down) ≫ _) = _
  rw [← SSet.yonedaEquiv_symm_comp,Category.assoc]
  change _ ≫ uncurry (SSet.yonedaEquiv.symm z.down ≫ (SmallCategories.core _).ι ≫
    (pre f).app D.val) = _
  rw [← Category.assoc,uncurry_pre_app]
  ext t x
  rfl

abbrev merge := SimplexCategory.σ (0 : Fin 2)
abbrev Args (B D : InfinityCategory.{u}) (i j : Fin 3) (m : SimplexCategory) :=
  Input true B D (merge.toOrderHom i) (merge.toOrderHom j) m

def label (i j : Fin 3) (g : Args B D i j m) (h : i ≤ j) :
    Label true (objs A B D i) (objs A B D j) m :=
  match i,j with
  | 0,0 => flat (A := A) (B := A) (𝟙 _)
  | 1,1 => flat (A := B) (B := B) (𝟙 _)
  | 2,2 => flat (A := D) (B := D) (𝟙 _)
  | 0,1 => flat (A := A) (B := B) f
  | 1,2 => g rfl rfl
  | 0,2 => pull (A := A) f (g rfl rfl)
  | 1,0 | 2,0 | 2,1 => False.elim (by revert h; decide)

variable {i j k : Fin 3}
lemma label_id (g : Args B D i i m) (h : i ≤ i) :
    (label (A := A) f i i g h).val = snd _ _ := by fin_cases i <;> rfl

lemma label_nat (g : Args B D i j m) (q : Args B D i j l) (h : i ≤ j) (a : l ⟶ m)
    (w : ∀ e v, q e v = reindex a (g e v)) :
    label (A := A) f i j q h = reindex a (label (A := A) f i j g h) := by
  fin_cases i <;> fin_cases j <;> try first | contradiction | rfl
  · exact (congrArg (pull (A := A) f) (w rfl rfl)).trans (pull_nat _ _ _)
  exact w rfl rfl

lemma label_union (g : Args B D i j m) (q : Args B D j k m) (r : Args B D i k m)
    (h : i ≤ j) (u : j ≤ k) (w : i ≤ k)
    (fr : ∀ e b v, r e v = q b v) (bk : ∀ e b v, r e v = g e b) :
    ∀ x, run (label (A := A) f i k r w).val x = run (label (A := A) f j k q u).val
      (run (label (A := A) f i j g h).val x) := by
  rcases h.eq_or_lt with rfl|ij
  · have : r = q := funext fun e => funext fun v => fr e e v
    subst r
    rw [label_id]
    exact fun _ => rfl
  rcases u.eq_or_lt with rfl|jk
  · have : r = g := funext fun e => funext fun v => bk e v v
    subst r
    rw [label_id]
    exact fun _ => rfl
  obtain ⟨rfl,rfl,rfl⟩ := (show ∀ a b c : Fin 3, a < b → b < c →
    a = 0 ∧ b = 1 ∧ c = 2 by decide) i j k ij jk
  intro x
  exact congrArg (fun y : Label true B D m => run y.val (f.app _ x)) (fr rfl rfl rfl)

variable (R : Record true B D (up (homCore B D))) (p : n ⟶ ⦋2⦌)
  (z : (up (homCore B D)).obj (op n))

def cell : CoherentSimplex Quasicategory true n where
  ob i := objs A B D (p.toOrderHom i)
  act _ _ _ _ h := (label (A := A) f _ _ (R.read (p ≫ merge) z h) (Post.ordered p h)).val
  inv _ _ _ _ h := (label (A := A) f _ _ (R.read (p ≫ merge) z h) (Post.ordered p h)).property
  natural _ _ _ _ h _ a _ := congrArg Subtype.val
    (label_nat (A := A) f _ _ (Post.ordered p h) a (R.vert (p ≫ merge) z a h))
  unit _ _ _ _ _ _ := by erw [label_id]; rfl
  comp _ _ _ _ _ _ _ h u w v := label_union (A := A) f _ _ _ _ _ _
    (R.front (p ≫ merge) z h u w v) (R.back (p ≫ merge) z h u w v)

def prism : Δ[2] ⊗ up (homCore B D) ⟶ Categories.{u} where
  app _ := ↾fun x => cell (A := A) f R (stdSimplex.objEquiv x.1) x.2
  naturality := by
    intro n l a
    ext x
    let q := stdSimplex.objEquiv x.1
    refine eqActs rfl ?_
    intro i j k t h
    apply heq_of_eq
    have e : R.read ((a.unop ≫ q) ≫ merge) ((up (homCore B D)).map a x.2) h =
        R.read (q ≫ merge) x.2 (admissible_image a.unop h) :=
      funext fun b => funext fun c => R.horiz (q ≫ merge) x.2 a.unop h b c
    exact congrArg (fun g => (label (A := A) f _ _ g (Post.ordered (a.unop ≫ q) h)).val) e

variable (q : n ⟶ ⦋1⦌)
lemma fixed : cell (A := A) f R (q ≫ SimplexCategory.δ 2) z =
    CoherentSimplex.restrict q (Arrows.arrow (A := A) (B := B) f) := by
  apply eqActs
  · funext i
    change objs A B D ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side A B (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have step : ∀ (a b : Fin 2) (g : Args B D
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom b) k)
      (u v), HEq (label (A := A) f _ _ g u).val (entry a b
        (fun _ _ => flat (m := k) (A := A) (B := B) f) v).val := by
    intro a b g u v
    fin_cases a <;> fin_cases b <;> first | contradiction | rfl
  exact step _ _ _ (Post.ordered (q ≫ SimplexCategory.δ 2) h) (MotMappingEnriched.ordered q h)

lemma varying : cell (A := A) f R (q ≫ SimplexCategory.δ 0) z = build q z R := by
  have e : (q ≫ SimplexCategory.δ 0) ≫ merge = q := by
    rw [Category.assoc,show SimplexCategory.δ 0 ≫ merge = 𝟙 _ by
      ext i : 3; fin_cases i <;> rfl,Category.comp_id]
  refine eqActs ?_ ?_
  · funext i
    change objs A B D ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side B D (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have step : ∀ (a b : Fin 2) (g : Args B D
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (0 : Fin 3)).toOrderHom b) k)
      (y : Input true B D a b k) (u v), (∀ l r s t, g l r = y s t) →
      HEq (label (A := A) f _ _ g u).val (entry a b y v).val := by
    intro a b g y u v w
    fin_cases a <;> fin_cases b <;> try first | contradiction | rfl
    exact heq_of_eq (congrArg Subtype.val (w rfl rfl rfl rfl))
  exact step _ _ _ _ (Post.ordered (q ≫ SimplexCategory.δ 0) h)
    (MotMappingEnriched.ordered q h) (Post.read_eq R z e h)

lemma pull_read {i j : Index n} {t : Flag n m} (h : Admissible i j t) (e v) :
    pull (A := A) f ((Compare.canonical B D).read q z h e v) =
      (Compare.canonical A D).read q ((restrictCore A B D f).app _ z) h e v := by
  exact (pull_nat f (raw B D z) _).trans
    (congrArg (reindex _) (raw_pull (A := A) f z).symm)

lemma diagonalCell : cell (A := A) f (Compare.canonical B D) (q ≫ SimplexCategory.δ 1) z =
    build q ((restrictCore A B D f).app _ z) (Compare.canonical A D) := by
  have e : (q ≫ SimplexCategory.δ 1) ≫ merge = q := by
    rw [Category.assoc,show SimplexCategory.δ 1 ≫ merge = 𝟙 _ by
      ext i : 3; fin_cases i <;> rfl,Category.comp_id]
  refine eqActs ?_ ?_
  · funext i
    change objs A B D ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side A D (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have step : ∀ (a b : Fin 2) (g : Args B D
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (1 : Fin 3)).toOrderHom b) k)
      (y : Input true A D a b k) (u v), (∀ l r s t, pull (A := A) f (g l r) = y s t) →
      HEq (label (A := A) f _ _ g u).val (entry a b y v).val := by
    intro a b g y u v w
    fin_cases a <;> fin_cases b <;> try first | contradiction | rfl
    exact heq_of_eq (congrArg Subtype.val (w rfl rfl rfl rfl))
  refine step _ _ ((Compare.canonical B D).read ((q ≫ SimplexCategory.δ 1) ≫ merge) z h)
    ((Compare.canonical A D).read q ((restrictCore A B D f).app _ z) h)
    (Post.ordered (q ≫ SimplexCategory.δ 1) h) (MotMappingEnriched.ordered q h) ?_
  intro l r s t'
  exact (congrArg (pull (A := A) f) (Post.read_eq (Compare.canonical B D) z e h l r s t')).trans
    (pull_read (A := A) f z q h s t')

lemma panel_into (A B : InfinityCategory.{u}) :
    uncurry (into A B ≫ forgetEndpoints _ _) = (panel (Compare.canonical A B)).H := by
  rw [← Post.panel_decode,into,Equiv.apply_symm_apply]

theorem preTriangles (A B D : InfinityCategory.{u}) (f : A.val ⟶ B.val) :
    ∃ h : up (homCore B D) ⟶ Mapping Δ[2] Categories,
      h ≫ edgeRestriction _ 2 = SSet.const (Named ((SSet.yonedaEquiv (X := Categories)
        (n := ⦋1⦌)).symm (Arrows.arrow (A := A) (B := B) f))) ∧
      h ≫ edgeRestriction _ 0 = into B D ≫ forgetEndpoints _ _ ∧
      h ≫ edgeRestriction _ 1 = restrictCore A B D f ≫ into A D ≫ forgetEndpoints _ _ := by
  refine ⟨curry (prism (A := A) f (Compare.canonical B D)), ?_, ?_, ?_⟩
  · apply uncurry_injective
    erw [edgeRestriction,uncurry_pre_app,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry]
    ext m x
    exact fixed _ _ _ _
  · apply uncurry_injective
    erw [edgeRestriction,uncurry_pre_app,uncurry_curry,panel_into]
    ext m x
    exact varying _ _ _ _
  · apply uncurry_injective
    erw [edgeRestriction,uncurry_pre_app,uncurry_curry,uncurry_natural_left,panel_into]
    ext m x
    exact diagonalCell _ _ _

abbrev liftedName (A B : InfinityCategory.{u}) (f : A.val ⟶ B.val) :
    Vertex (up (homCore A B)) := ULift.up ((vertexCore _).symm (Named f))

theorem intoVertex (A B : InfinityCategory.{u}) (f : A.val ⟶ B.val) :
    (into A B ≫ forgetEndpoints _ _).app _ (liftedName A B f) =
      Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm
        (Arrows.arrow (A := A) (B := B) f)) := by
  rfl

lemma comparison (X Y : InfinityCategory.{u}) :
    PreTriangles.Comparison X Y (into X Y ≫ forgetEndpoints _ _) := by
  intro n p z
  erw [panel_into]
  constructor
  · intro i
    change side X Y (p.toOrderHom i) = _
    generalize p.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j m s h
  constructor
  · exact same (panel (Compare.canonical X Y)) p z h
  intro e v
  refine ⟨MotMappingEnriched.lastLower p h e,MotMappingEnriched.last_spec p h e,?_⟩
  refine (entry_cross ((Compare.canonical X Y).read p z h) (MotMappingEnriched.ordered p h) e v).trans ?_
  apply heq_of_eq
  have eq : SSet.yonedaEquiv.symm z.down ≫ (SmallCategories.core _).ι =
      (SSet.yonedaEquiv (X := Mapping X.val Y.val) (n := n)).symm z.down.val :=
    SSet.yonedaEquiv_symm_comp _ _
  dsimp only [Compare.canonical,reindex,raw,receive]
  erw [eq]

theorem preTrianglesSpec : PreTriangles.Expected.preTriangles.{u} := by
  intro A B D f
  exact ⟨_,_,restrictCore A B D f,Arrows.arrow (A := A) (B := B) f,
    comparison B D,comparison A D,⟨rfl,rfl,HEq.rfl⟩,fun _ _ => rfl,preTriangles A B D f⟩

theorem intoVertexSpec : PreTriangles.Expected.intoVertex.{u} := by
  intro A B f
  exact ⟨_,Arrows.arrow (A := A) (B := B) f,liftedName A B f,
    comparison A B,⟨rfl,rfl,HEq.rfl⟩,rfl,intoVertex A B f⟩

end GeoVolumeTwo.MotInversePreTriangles
