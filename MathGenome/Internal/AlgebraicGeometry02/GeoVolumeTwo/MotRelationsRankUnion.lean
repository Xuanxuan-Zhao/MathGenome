import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsRankUnion
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsRankSquare
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankSection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTests

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankSquare
/-!
# Colimits of the cover by small subdiagrams

Choose coherent extensions of the stage colimits together with the given
colimit over the whole diagram. The incidence simplicial set records each
simplex together with a chain of stages containing it. Descent along its
projection and extension of a square of stage cocones compare the assembled
cocone with an arbitrary colimit of its diagram.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotRelationsRank
open Mot
variable {κ : Cardinal.{v}} {X : SSet.{u}}
lemma stage_mono : Monotone (stage (κ := κ) (X := X)) := by
  intro s t h
  exact iSup_le fun i => le_iSup (fun j : t.val => j.val.subcomplex) ⟨i.val, h i.property⟩

lemma cover (hκ : κ.IsRegular) : (⨆ s : Parts κ X, stage s) = ⊤ := by
  apply top_unique
  rw [← SSet.N.iSup_subcomplex_eq_top]
  refine iSup_le fun i => ?_
  let s : Parts κ X := ⟨{i}, hasCardinalLT_of_finite _ _ hκ.aleph0_le⟩
  exact le_trans (le_iSup (fun j : s.val => j.val.subcomplex) ⟨i, rfl⟩)
    (le_iSup stage s)

section Support

/-- The category of lifts of a simplex to members of the cover is a poset. -/
abbrev Support (κ : Cardinal.{v}) {n : ℕ} (x : X _⦋n⦌) :=
  {s : Parts κ X // x ∈ (stage s).obj _}

variable {n : ℕ} (x : X _⦋n⦌)

lemma support_nonempty (reg : κ.IsRegular) : Nonempty (Support κ x) := by
  have h : x ∈ (⨆ s : Parts κ X, stage s).obj _ := by rw [cover reg]; trivial
  simp only [CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at h
  exact ⟨⟨h.choose, h.choose_spec⟩⟩

lemma support_degenerate (hx : x ∈ X.degenerate n) (s : Support κ x) :
    (⟨x,s.property⟩ : (stage s.val).toSSet _⦋n⦌) ∈ (stage s.val).toSSet.degenerate n :=
  ((stage s.val).mem_degenerate_iff _).mpr hx

variable {P : Type u} [PartialOrder P]

def interpolate (f g : P → P) (hf : Monotone f) (hg : Monotone g) (h : f ≤ g)
    {m : SimplexCategoryᵒᵖ} (a : (nerve P).obj m) (t : Δ[1].obj m) :
    (nerve P).obj m where
  obj i := if SSet.stdSimplex.asOrderHom t i = 0 then f (a.obj i) else g (a.obj i)
  map {i j} e := homOfLE (by
    have l := leOfHom (a.map e)
    have w := (SSet.stdSimplex.asOrderHom t).monotone (leOfHom e)
    split_ifs with hi hj hj
    · exact hf l
    · exact (hf l).trans (h _)
    · exact False.elim (hi (le_antisymm (w.trans_eq hj) (Fin.zero_le _)))
    · exact hg l)

def nerveHomotopy (f g : P → P) (hf : Monotone f) (hg : Monotone g) (h : f ≤ g) :
    SSet.Homotopy (nerveMap hf.functor) (nerveMap hg.functor) where
  h := { app := fun _ => ↾fun a => interpolate f g hf hg h a.1 a.2
         naturality := by intros; ext a i; rfl }
  h₀ := by ext m a i; rfl
  h₁ := by ext m a i; rfl
  rel := by ext m a i; exact False.elim a.1.property

/-- The identity and a constant map on the nerve of the lift category
are both homotopic to union with one fixed support. -/
lemma support_contraction (reg : κ.IsRegular) :
    ∃ (p : Vertex (nerve (Support κ x))) (F : nerve (Support κ x) ⟶ nerve (Support κ x)),
      Nonempty (SSet.Homotopy (𝟙 _) F) ∧ Nonempty (SSet.Homotopy (SSet.const p) F) := by
  obtain ⟨s⟩ := support_nonempty x reg
  let U (t : Support κ x) : Parts κ X :=
    ⟨t.val.val ∪ s.val.val, hasCardinalLT_union reg.aleph0_le t.val.property s.val.property⟩
  have left (t) : t.val ≤ U t := Set.subset_union_left
  let g (t : Support κ x) : Support κ x :=
    ⟨U t, stage_mono (left t) _ t.property⟩
  have mg : Monotone g := fun _ _ h => Set.union_subset_union h le_rfl
  refine ⟨ComposableArrows.mk₀ s, nerveMap mg.functor, ?_, ?_⟩
  · have e : nerveMap (monotone_id (α := Support κ x)).functor = 𝟙 _ := by ext m a i; rfl
    rw [← e]
    exact ⟨nerveHomotopy id g monotone_id mg left⟩
  · have mc : Monotone (fun _ : Support κ x => s) := monotone_const
    have e : nerveMap mc.functor = SSet.const (ComposableArrows.mk₀ s) := by ext m a i; rfl
    rw [← e]
    exact ⟨nerveHomotopy _ g mc mg (fun _ => Set.subset_union_right)⟩

end Support
end GeoVolumeTwo.MotRelationsRank

namespace GeoVolumeTwo.MotRelationsRankUnion
open Mot MotMappingCore Pointwise SSet
variable {P : Type u} [PartialOrder P]

open Mot.MappingCore Mot.MappingUniversal MonoidalClosed Comparison
variable {C J : SSet.{u}}

open MotMappingPointwise Border

variable {K L : SSet.{u}}

def restrictCocone (f : J ⟶ C) (j : K ⟶ J) : cocones f ⟶ cocones (j ≫ f) :=
  mapPaths (𝟙 C) ((pre j).app C)
    (by
      rw [Category.id_comp,fixedDiagram,fixedDiagram,Category.assoc]
      congr 1)
    (by
      rw [Category.id_comp]
      apply uncurry_injective
      rw [uncurry_pre_app,diagonal,diagonal,uncurry_curry,uncurry_curry]
      rfl)

lemma restrictId (f : J ⟶ C) : restrictCocone f (𝟙 J) = 𝟙 (cocones f) := by
  apply over_ext
  · rfl
  · change leg _ _ ≫ act ((pre (𝟙 J)).app C) = 𝟙 _ ≫ leg _ _
    simp [act]

lemma restrictComp (f : J ⟶ C) (j : K ⟶ J) (k : L ⟶ K) :
    restrictCocone f j ≫ restrictCocone (j ≫ f) k = restrictCocone f (k ≫ j) := by
  apply over_ext
  · rfl
  · have h := actComp (leg (fixedDiagram f) (diagonal J C)) ((pre j).app C) ((pre k).app C)
    rw [← NatTrans.comp_app,← pre_map] at h
    exact h

open MotRelationsRank
variable {κ : Cardinal.{v}}

def piece (J : SSet.{u}) (κ : Cardinal.{v}) : WithTop (Parts κ J) → SSet.{u}
  | ⊤ => J
  | (i : Parts κ J) => (stage i).toSSet

def incl : ∀ i : WithTop (Parts κ J), piece J κ i ⟶ J
  | ⊤ => 𝟙 J
  | (i : Parts κ J) => (stage i).ι

def pull (f : J ⟶ C) {i j : WithTop (Parts κ J)} (h : i ≤ j) :
    cocones (incl j ≫ f) ⟶ cocones (incl i ≫ f) := by
  cases j with
  | top => exact restrictCocone f (incl i)
  | coe j =>
    cases i with
    | top => exact False.elim (WithTop.coe_lt_top _ |>.not_ge h)
    | coe i => exact restrictCocone ((stage j).ι ≫ f) (Subcomplex.homOfLE (stage_mono (WithTop.coe_le_coe.mp h)))

def stages (f : J ⟶ C) (c : Vertex (cocones f))
    (d : ∀ i : Parts κ J, Vertex (cocones ((stage i).ι ≫ f))) :
    System (WithTop (Parts κ J)) where
  D i := cocones (incl i ≫ f)
  res := pull f
  one := by
    intro i
    cases i with
    | top => exact restrictId f
    | coe i => exact restrictId ((stage i).ι ≫ f)
  comp := by
    intro i j k a b
    cases k with
    | top =>
      cases j with
      | top => exact restrictComp f (𝟙 J) (incl i)
      | coe j =>
        cases i with
        | top => exact False.elim (WithTop.coe_lt_top _ |>.not_ge a)
        | coe i => exact restrictComp f (stage j).ι (Subcomplex.homOfLE (stage_mono (WithTop.coe_le_coe.mp a)))
    | coe k =>
      cases j with
      | top => exact False.elim (WithTop.coe_lt_top _ |>.not_ge b)
      | coe j =>
        cases i with
        | top => exact False.elim (WithTop.coe_lt_top _ |>.not_ge a)
        | coe i => exact restrictComp ((stage k).ι ≫ f) (Subcomplex.homOfLE (stage_mono (WithTop.coe_le_coe.mp b))) (Subcomplex.homOfLE (stage_mono (WithTop.coe_le_coe.mp a)))
  v i := by cases i with
            | top => exact c
            | coe i => exact d i

variable (f : J ⟶ C) (c : Vertex (cocones f))
    (d : ∀ i : Parts κ J, Vertex (cocones ((stage i).ι ≫ f)))

def apexMap (i : WithTop (Parts κ J)) : (stages f c d).D i ⟶ C :=
  base (fixedDiagram (incl i ≫ f)) (diagonal _ _)

lemma pullApex {i j : WithTop (Parts κ J)} (h : i ≤ j) :
    (stages f c d).res h ≫ apexMap f c d i = apexMap f c d j := by
  cases j with
  | top => rfl
  | coe j =>
    cases i with
    | top => exact False.elim (WithTop.not_top_le_coe _ h)
    | coe i => rfl

/-- The entire coherent simplex has a common apex simplex, which can be
read at the first index or any smaller one. -/
def apexDiagram : (stages f c d).total ⟶ C :=
  System.projectTotal _ (apexMap f c d) (fun h => pullApex f c d h)

theorem coherent [C.Quasicategory] (hc : IsColimit f c)
    (hd : ∀ i, IsColimit _ (d i)) :
    ∃ q : nerve (WithTop (Parts κ J)) ⟶ (stages f c d).total,
      q ≫ (stages f c d).proj = 𝟙 _ := by
  let F := stages f c d
  have init : F.Fills := by
    apply System.fills_of_initial
    · intro i
      change (cocones (incl i ≫ f)).Quasicategory
      exact pathsQuasi _ _
    · intro i
      cases i with
      | top => exact hc
      | coe i => exact hd i
  exact System.assemble init

lemma apexDiagramVertex {q : nerve (WithTop (Parts κ J)) ⟶ (stages f c d).total}
    (hq : q ≫ (stages f c d).proj = 𝟙 _) (x : Vertex (nerve (WithTop (Parts κ J)))) :
    (q ≫ apexDiagram f c d).app _ x =
      (apexMap f c d (x.obj 0)).app _ ((stages f c d).v (x.obj 0)) := by
  let y : Vertex (stages f c d).total := q.app _ x
  have he : y.p = x := by
    have r := ConcreteCategory.congr_hom (NatTrans.congr_app hq (Opposite.op ⦋0⦌)) x
    exact r
  change (apexMap f c d (y.p.obj 0)).app _ (System.readAt y _ le_rfl) = _
  rw [System.readVertex y _ rfl,he]

def up (P : Type u) [PartialOrder P] : nerve P ⟶ nerve (WithTop P) :=
  nerveMap (show Monotone (fun i : P => (↑i : WithTop P)) from
    fun _ _ h => WithTop.coe_le_coe.mpr h).functor

def tip (P : Type u) [PartialOrder P] : Vertex (nerve (WithTop P)) :=
  ComposableArrows.mk₀ ⊤

def conePrism (P : Type u) [PartialOrder P] :
    Prism (𝟙_ SSet) (up P) (SSet.const (tip P)) := by
  let H : nerve P ⊗ (Δ[1] ⊗ 𝟙_ SSet) ⟶ nerve (WithTop P) :=
    { app := fun m => ↾fun x =>
        interpolate id (fun _ => ⊤) monotone_id monotone_const (fun _ => le_top)
          ((up P).app _ x.1) x.2.1
      naturality := by intros; ext x i; rfl }
  exact ⟨H, by ext m x i; rfl, by ext m x i; rfl⟩

def takeCone (G : nerve (WithTop P) ⟶ C) :
    {b : Vertex (cocones (up P ≫ G)) // apex _ b = G.app _ (tip P)} := by
  let y := G.app _ (tip P)
  let h : Prism (𝟙_ SSet) (up P ≫ G) (SSet.const y) := by
    refine ⟨(conePrism P).val ≫ G,?_,?_⟩
    · rw [← Category.assoc,(conePrism P).property.1,Category.assoc]
    · rw [← Category.assoc,(conePrism P).property.2,Category.assoc,SSet.const_comp]
  let e := ((prismEquiv _ _ _).symm h).app (Opposite.op ⦋0⦌) PUnit.unit
  refine ⟨⟨(y, e.val.2), ?_⟩,rfl⟩
  change (Named (up P ≫ G), (diagonal (nerve P) _).app _ y) = _
  rw [diagonalNamed]
  exact e.property

theorem assembleCone [C.Quasicategory] (hc : IsColimit f c)
    (hd : ∀ i, IsColimit _ (d i)) :
    ∃ g : nerve (Parts κ J) ⟶ C,
      (∀ j : Vertex (nerve (Parts κ J)), g.app _ j = apex _ (d (j.obj 0))) ∧
        ∃ b : Vertex (cocones g), apex g b = apex f c := by
  obtain ⟨q,hq⟩ := coherent f c d hc hd
  let G := q ≫ apexDiagram f c d
  have hG := apexDiagramVertex f c d hq
  obtain ⟨b,hb⟩ := takeCone G
  exact ⟨up _ ≫ G,fun j => hG ((up _).app _ j),b,hb.trans (hG _)⟩

open SSet.HomotopyCategory

/-- An endomorphism calculation for comparing colimits over two shapes.
Only the two composites on the apices have to agree with identities. -/
lemma splitAtApex [C.Quasicategory] {g : K ⟶ C} {b b' : Vertex (cocones g)}
    (hb' : IsColimit g b')
    (a r : pt ⟶ Arr (cocones g))
    (s : a ≫ src _ = SSet.const b') (t : a ≫ tgt _ = SSet.const b)
    (u : r ≫ src _ = SSet.const b) (v : r ≫ tgt _ = SSet.const b')
    (hr : let p : cocones g ⟶ C := base (fixedDiagram g) (diagonal K C)
          homMk ((edgeOf r u v).map p) ≫ homMk ((edgeOf a s t).map p) = 𝟙 _) :
    IsColimit g b := by
  let p : cocones g ⟶ C := base (fixedDiagram g) (diagonal K C)
  have : (cocones g).Quasicategory := pathsQuasi _ _
  have ha : homMk ((edgeOf a s t).map p) ≫ homMk ((edgeOf r u v).map p) = 𝟙 _ := by
    rw [← mapHomotopyCategory_map_homMk,← mapHomotopyCategory_map_homMk]
    exact ((mapHomotopyCategory p).map_comp _ _).symm.trans (by rw [compId (hb' b') a r s t u v]; exact (mapHomotopyCategory p).map_id _)
  apply moveInitial a s t _ hb'
  apply pathsGood
  exact (good_iff ((edgeOf a s t).map p)).mpr ⟨_,ha,hr⟩

lemma apexIdentity [C.Quasicategory] (hc : IsColimit f c)
    {z : Vertex (cocones f)} (r a : pt ⟶ Arr (cocones f))
    (s : r ≫ src _ = SSet.const c) (t : r ≫ tgt _ = SSet.const z)
    (u : a ≫ src _ = SSet.const z) (v : a ≫ tgt _ = SSet.const c) :
    let p : cocones f ⟶ C := base (fixedDiagram f) (diagonal J C)
    homMk ((edgeOf r s t).map p) ≫ homMk ((edgeOf a u v).map p) = 𝟙 _ := by
  have : (cocones f).Quasicategory := pathsQuasi _ _
  let p : cocones f ⟶ C := base (fixedDiagram f) (diagonal J C)
  change homMk ((edgeOf r s t).map p) ≫ homMk ((edgeOf a u v).map p) = _
  rw [← mapHomotopyCategory_map_homMk,← mapHomotopyCategory_map_homMk]
  exact ((mapHomotopyCategory p).map_comp _ _).symm.trans (by rw [compId (hc c) r a s t u v]; exact (mapHomotopyCategory p).map_id _)

lemma transferComposite {x y x' y' : Vertex C} (r : Edge x y) (a : Edge y x)
    (r' : Edge x' y') (a' : Edge y' x')
    (hr : r.edge = r'.edge) (ha : a.edge = a'.edge)
    (h : homMk r ≫ homMk a = 𝟙 _) : homMk r' ≫ homMk a' = 𝟙 _ := by
  have sx := r.src_eq.symm.trans ((congrArg (C.δ 1) hr).trans r'.src_eq)
  have sy := r.tgt_eq.symm.trans ((congrArg (C.δ 0) hr).trans r'.tgt_eq)
  subst x' y'
  rwa [← Edge.ext hr, ← Edge.ext ha]

structure Track {A : SSet.{u}} (x y : Vertex A) where
  path : pt ⟶ Arr A
  start : path ≫ src A = SSet.const x
  finish : path ≫ tgt A = SSet.const y

lemma fromInitial {A : SSet.{u}} {x y : Vertex A}
    (h : Contractible (mappingSpace x y)) : Nonempty (Track x y) := by
  obtain ⟨a,_⟩ := obtainArrow h
  exact ⟨⟨_,(mem a).1,(mem a).2⟩⟩

def Track.project {g : K ⟶ C} {x y : Vertex (cocones g)} (a : Track x y) : C _⦋1⦌ :=
  (readSimplex a.path).val.1

/-- It suffices to compare a single incoming arrow to the constructed cocone
and a single outgoing arrow from the original colimit. -/
lemma compare [C.Quasicategory] (hc : IsColimit f c)
    {g : K ⟶ C} (b b' : Vertex (cocones g)) (hb' : IsColimit g b')
    (R : Vertex (cocones f) → Prop)
    (descend : ∀ a : Track b' b, ∃ z, R z ∧ ∃ l : Track z c, l.project = a.project)
    (extend : ∀ z, R z → ∀ r : Track c z, ∃ t : Track b b', r.project = t.project) :
    IsColimit g b := by
  obtain ⟨a⟩ := fromInitial (hb' b)
  obtain ⟨z,hz,l,hl⟩ := descend a
  obtain ⟨r⟩ := fromInitial (hc z)
  obtain ⟨t,ht⟩ := extend z hz r
  apply splitAtApex hb' a.path t.path a.start a.finish t.start t.finish
  let p : cocones f ⟶ C := base (fixedDiagram f) (diagonal J C)
  exact transferComposite ((edgeOf r.path r.start r.finish).map p)
    ((edgeOf l.path l.start l.finish).map p) _ _ ht hl
    (apexIdentity f c hc r.path l.path r.start r.finish l.start l.finish)

private lemma nerveSize (P : Type u) [PartialOrder P] [Small.{v} P] :
    Small.{v} (nerve P).N := by
  have : ∀ n, Small.{v} ((nerve P).nonDegenerate n) := by
    intro n
    apply small_of_injective (f := fun x : (nerve P).nonDegenerate n => x.val.obj)
    exact fun _ _ e => Subtype.ext (nerve.ext_of_isThin e)
  apply small_of_surjective (f := fun x : Σ n, (nerve P).nonDegenerate n =>
    SSet.N.mk x.2.val x.2.property)
  intro x
  obtain ⟨n,y,rfl⟩ := x.mk_surjective
  exact ⟨⟨n,y⟩,rfl⟩

end GeoVolumeTwo.MotRelationsRankUnion

namespace GeoVolumeTwo.MotRelationsRankUnion
open Mot MotMappingCore Pointwise SSet

namespace LocalLift
variable {X Y B E : SSet.{u}} (π : Y ⟶ X) (A : Y.Subcomplex)
    (a : (A : SSet) ⟶ E) (p : E ⟶ B) (b : Y ⟶ B)

/-- A lift over a simplex of the base, including compatible values at
all its restrictions. -/
structure Chart (m : SimplexCategoryᵒᵖ) where
  x : X.obj m
  val : ∀ {l} (θ : m ⟶ l) (y : Y.obj l), π.app _ y = X.map θ x → E.obj l
  nat : ∀ {l k} (θ : m ⟶ l) (φ : l ⟶ k) (y : Y.obj l) h h',
    E.map φ (val θ y h) = val (θ ≫ φ) (Y.map φ y) h'
  over : ∀ {l} (θ : m ⟶ l) y h, p.app _ (val θ y h) = b.app _ y
  fixed : ∀ {l} (θ : m ⟶ l) y h (hy : y ∈ A.obj l), val θ y h = a.app _ ⟨y,hy⟩

variable {π A a p b}
@[ext] lemma Chart.ext' {m} (c d : Chart π A a p b m) (e : c.x = d.x)
    (h : ∀ {l} (θ : m ⟶ l) y hc hd, c.val θ y hc = d.val θ y hd) : c = d := by
  cases c; cases d; cases e
  congr 1
  funext l θ y hy
  exact h θ y hy hy

def Chart.cut {m l} (c : Chart π A a p b m) (φ : m ⟶ l) : Chart π A a p b l where
  x := X.map φ c.x
  val θ y h := c.val (φ ≫ θ) y (by rw [Functor.map_comp_apply]; exact h)
  nat θ ψ y h h' := by
    dsimp only
    simp only [← Category.assoc]
    apply c.nat
  over _ _ _ := c.over _ _ _
  fixed _ _ _ _ := c.fixed _ _ _ _

variable (π A a p b)
def charts : SSet.{u} where
  obj := Chart π A a p b
  map φ := ↾fun c => c.cut φ
  map_id := by
    intro m
    apply ConcreteCategory.hom_ext
    intro c
    apply Chart.ext'
    · exact ConcreteCategory.congr_hom (X.map_id m) c.x
    · intros; dsimp [Chart.cut]; simp
  map_comp := by
    intros
    apply ConcreteCategory.hom_ext
    intro c
    apply Chart.ext'
    · exact Functor.map_comp_apply _ _ _ _
    · intros; dsimp [Chart.cut]; simp

def forget : charts π A a p b ⟶ X where
  app _ := ↾fun c => c.x
  naturality := by intros; rfl

variable {π A a p b}

def read {m} (c : Chart π A a p b m) (y : Y.obj m) (h : π.app _ y = c.x) :=
  c.val (𝟙 _) y (by simpa)

lemma along {T : SSet.{u}} (q : T ⟶ charts π A a p b)
    {m l} (θ : m ⟶ l) (z : T.obj m) (y : Y.obj l) h :
    ∀ h', (q.app _ z : Chart π A a p b m).val θ y h = read (q.app _ (T.map θ z)) y h' := by
  have w : q.app _ (T.map θ z) = (q.app _ z : Chart π A a p b m).cut θ :=
    NatTrans.naturality_apply q θ z
  rw [w]
  intro h'
  dsimp [read,Chart.cut]; simp

lemma readNat {T : SSet.{u}} (q : T ⟶ charts π A a p b)
    {m l} (θ : m ⟶ l) (z : T.obj m) (y : Y.obj m) h h' :
    E.map θ (read (q.app _ z) y h) = read (q.app _ (T.map θ z)) (Y.map θ y) h' := by
  have hh : π.app _ (Y.map θ y) = X.map θ (q.app _ z : Chart π A a p b m).x := by
    rw [NatTrans.naturality_apply,h]
  refine Eq.trans ?_ (along q θ z _ hh h')
  unfold read
  refine ((q.app _ z : Chart π A a p b m).nat (𝟙 _) θ y _ (by simpa using hh)).trans ?_
  simp

variable {T : SSet.{u}} {t : T ⟶ X}

def pair {m l} (θ : m ⟶ l) (z : T.obj m) (y : Y.obj l)
    (h : π.app _ y = X.map θ (t.app _ z)) : (fiberProduct π t).obj l :=
  ⟨(y,T.map θ z),by exact h.trans (NatTrans.naturality_apply t θ z).symm⟩

def encode (u : fiberProduct π t ⟶ E) (hu : u ≫ p = first π t ≫ b)
    (ha : ∀ {m} (z : (fiberProduct π t).obj m) (h : z.val.1 ∈ A.obj m),
      u.app _ z = a.app _ ⟨_,h⟩) :
    T ⟶ charts π A a p b where
  app m := ↾fun z => {
    x := t.app _ z
    val θ y h := u.app _ (pair θ z y h)
    nat := by
      intro l k θ φ y h h'
      rw [← NatTrans.naturality_apply]
      exact congrArg (u.app _ ·) (Subtype.ext (Prod.ext rfl
        (by have w := Functor.map_comp_apply T θ φ z; exact w.symm)))
    over := by
      intro l θ y h
      have w := ConcreteCategory.congr_hom (NatTrans.congr_app hu l) (pair θ z y h)
      exact w
    fixed := by intros; apply ha }
  naturality := by
    intro m l θ
    apply ConcreteCategory.hom_ext
    intro z
    apply Chart.ext'
    · exact NatTrans.naturality_apply t θ z
    · intro k φ y h h'
      exact congrArg (u.app _ ·) (Subtype.ext (Prod.ext rfl
        (by have w := Functor.map_comp_apply T θ φ z; exact w.symm)))

variable {n : ℕ} {x : Δ[n] ⟶ X}
abbrev box (π : Y ⟶ X) (x : Δ[n] ⟶ X) := fiberProduct π x

def rim (π : Y ⟶ X) (A : Y.Subcomplex) (x : Δ[n] ⟶ X) : (box π x).Subcomplex :=
  A.preimage (first π x) ⊔ (∂Δ[n]).preimage (second π x)

variable {q : (∂Δ[n] : SSet) ⟶ charts π A a p b}
  (hq : q ≫ forget π A a p b = ∂Δ[n].ι ≫ x)

include hq in
lemma eqBase {m} (z : (box π x).obj m) (h : z.val.2 ∈ ∂Δ[n].obj m) :
    π.app _ z.val.1 = (q.app _ ⟨_,h⟩ : Chart π A a p b m).x := by
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app hq m) ⟨_,h⟩
  exact z.property.trans w.symm

open Classical in
def rimVal {m} (z : (rim π A x : SSet).obj m) : E.obj m :=
  if h : z.val.val.2 ∈ ∂Δ[n].obj m then read (q.app _ ⟨_,h⟩) z.val.val.1 (eqBase hq z.val h)
  else a.app _ ⟨_,show z.val.val.1 ∈ A.obj m from z.property.resolve_right h⟩

lemma rimBd {m} (z : (rim π A x : SSet).obj m) (h : z.val.val.2 ∈ ∂Δ[n].obj m) :
    rimVal hq z = read (q.app _ ⟨_,h⟩) z.val.val.1 (eqBase hq z.val h) :=
  dite_eq_left h

lemma rimA {m} (z : (rim π A x : SSet).obj m) (h : z.val.val.1 ∈ A.obj m) :
    rimVal hq z = a.app _ ⟨_,h⟩ := by
  by_cases w : z.val.val.2 ∈ ∂Δ[n].obj m
  · rw [rimBd hq z w]
    exact (q.app _ ⟨_,w⟩ : Chart π A a p b m).fixed _ _ _ h
  · exact dite_eq_right w

def onRim : (rim π A x : SSet) ⟶ E where
  app _ := ↾fun z => rimVal hq z
  naturality := by
    intro m l φ
    apply ConcreteCategory.hom_ext
    intro z
    change rimVal hq ((rim π A x : SSet).map φ z) = E.map φ (rimVal hq z)
    rcases z.property with h|h
    · rw [rimA hq z h,rimA hq ((rim π A x : SSet).map φ z) (A.map φ h)]
      exact NatTrans.naturality_apply a φ ⟨_,h⟩
    · rw [rimBd hq z h,rimBd hq ((rim π A x : SSet).map φ z) (∂Δ[n].map φ h)]
      symm; apply readNat q φ ⟨_,h⟩

lemma onRim_over (ha : a ≫ p = A.ι ≫ b) :
    onRim hq ≫ p = (rim π A x).ι ≫ first π x ≫ b := by
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext
  intro z
  change p.app _ (rimVal hq z) = b.app _ z.val.val.1
  rcases z.property with h|h
  · rw [rimA hq z h]
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app ha m) ⟨_,h⟩
    exact w
  · rw [rimBd hq z h]
    exact (q.app _ ⟨_,h⟩ : Chart π A a p b m).over _ _ _

lemma solve (u : box π x ⟶ E) (hu : u ≫ p = first π x ≫ b)
    (hw : (rim π A x).ι ≫ u = onRim hq) :
    ∃ g : Δ[n] ⟶ charts π A a p b, ∂Δ[n].ι ≫ g = q ∧ g ≫ forget π A a p b = x := by
  have eq {m} (z : (rim π A x : SSet).obj m) : u.app _ z.val = rimVal hq z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hw m) z
  have fixed {m} (z : (box π x).obj m) (h : z.val.1 ∈ A.obj m) :
      u.app _ z = a.app _ ⟨_,h⟩ :=
    (eq ⟨z,Or.inl h⟩).trans (rimA hq _ h)
  refine ⟨encode u hu fixed,?_,rfl⟩
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply Chart.ext'
  · have w := ConcreteCategory.congr_hom (NatTrans.congr_app hq m) z
    exact w.symm
  intro l θ y h h'
  let t : (rim π A x : SSet).obj l :=
    ⟨pair (π := π) (t := x) θ z.val y h, Or.inr (∂Δ[n].map θ z.property)⟩
  exact (eq t).trans ((rimBd hq t (∂Δ[n].map θ z.property)).trans
    (along q θ z y h' (eqBase hq t.val (∂Δ[n].map θ z.property))).symm)

lemma localToGlobal (π : Y ⟶ X) (ha : a ≫ p = A.ι ≫ b)
    (localLift : ∀ (n : ℕ) (x : Δ[n] ⟶ X) (w : (rim π A x : SSet) ⟶ E),
      w ≫ p = (rim π A x).ι ≫ first π x ≫ b →
      ∃ u : box π x ⟶ E, u ≫ p = first π x ≫ b ∧ (rim π A x).ι ≫ u = w) :
    ∃ d : Y ⟶ E, d ≫ p = b ∧ A.ι ≫ d = a := by
  obtain ⟨g,hg⟩ := skeletalLift (forget π A a p b) (𝟙 X) (by
    intro n z q h
    rw [Category.comp_id] at h ⊢
    obtain ⟨u,hu,hw⟩ := localLift n _ _ (onRim_over h ha)
    exact solve h u hu hw)
  have e {m} (y : Y.obj m) : π.app _ y = (g.app _ (π.app _ y) : Chart π A a p b m).x := by
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app hg m) (π.app _ y)
    exact w.symm
  let d : Y ⟶ E := {
    app := fun _ => ↾fun y => read (g.app _ (π.app _ y)) y (e y)
    naturality := by
      intro m l θ
      apply ConcreteCategory.hom_ext
      intro y
      exact (readNat (π ≫ g) θ y y (e y) (e _)).symm }
  refine ⟨d,?_,?_⟩
  · apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; intro y
    exact (g.app _ (π.app _ y) : Chart π A a p b m).over _ _ _
  · apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; intro y
    exact (g.app _ (π.app _ y.val) : Chart π A a p b m).fixed _ _ _ y.property

open Mot.MappingUniversal Comparison MotKan MotFilteredCompactClosure MonoidalClosed
variable {C D : SSet.{u}}

abbrev endsMap (C : SSet.{u}) : Arr C ⟶ C ⊗ C := ends (src C) (tgt C)

lemma endsEq {f g : T ⟶ Arr C} :
    f ≫ endsMap C = g ≫ endsMap C ↔ ∀ j, f ≫ evalAt C 1 j = g ≫ evalAt C 1 j := by
  constructor
  · intro h j
    fin_cases j
    · exact congrArg (· ≫ fst C C) h
    · exact congrArg (· ≫ snd C C) h
  · intro h
    apply CartesianMonoidalCategory.hom_ext
    · exact h 0
    · exact h 1

lemma move [C.Quasicategory] (i : T ⟶ D) [Mono i] (k : Fin 2)
    (d : D ⟶ Arr C) (w : T ⊗ Δ[1] ⟶ Arr C)
    (l : endpoint _ k ≫ w = i ≫ d)
    (e : w ≫ endsMap C = (fst _ _ ≫ i ≫ d) ≫ endsMap C) :
    ∃ t : D ⊗ Δ[1] ⟶ Arr C, (i ▷ _) ≫ t = w ∧
      t ≫ endsMap C = (fst _ _ ≫ d) ≫ endsMap C := by
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  have := unitKan.{u}
  have eq {K : SSet.{u}} (r s : K ⟶ Arr (𝟙_ SSet.{u})) : r = s :=
    uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  obtain ⟨t,_,tw,_,te⟩ := Slices.arrowMove (toUnit C) i k d w
    (fst _ Δ[1] ≫ d ≫ act (toUnit C)) l (eq _ _) (eq _ _)
    (fun j => by rw [Category.assoc i,← Category.assoc]; exact endsEq.mp e j)
    (fun j => SemiCartesianMonoidalCategory.toUnit_unique _ _)
  exact ⟨t,tw,endsEq.mpr fun j => by rw [Category.assoc (fst _ _)]; exact te j⟩

lemma moveSide [C.Quasicategory] (S : D.Subcomplex) (w : (S : SSet) ⟶ Arr C)
    (u : D ⟶ C ⊗ C) (hw : w ≫ endsMap C = S.ι ≫ u)
    (H : (S : SSet) ⊗ Δ[1] ⟶ (S : SSet))
    (hh : H ≫ S.ι ≫ u = fst _ _ ≫ S.ι ≫ u)
    (i j : Fin 2) (d : D ⟶ Arr C) (hd : d ≫ endsMap C = u)
    (hi : (endpoint _ i ≫ H) ≫ w = S.ι ≫ d) :
    ∃ t : D ⟶ Arr C, t ≫ endsMap C = u ∧ S.ι ≫ t = (endpoint _ j ≫ H) ≫ w := by
  obtain ⟨g,ga,gb⟩ := move S.ι i d (H ≫ w)
    (by rw [← Category.assoc,hi])
    (by simp only [Category.assoc,hw,hd,hh])
  have nat : S.ι ≫ endpoint D j = endpoint _ j ≫ (S.ι ▷ _) := rfl
  refine ⟨endpoint D j ≫ g,?_,?_⟩
  · rw [Category.assoc,gb,Category.assoc,hd,← Category.assoc]
    exact Category.id_comp _
  · rw [← Category.assoc,nat,Category.assoc,ga,Category.assoc]

/-- A pair of relative contractions on the prescribed region, the second
starting at a map defined on the whole domain, suffices to extend legs. -/
lemma deform [C.Quasicategory] (S : D.Subcomplex) (w : (S : SSet) ⟶ Arr C)
    (u : D ⟶ C ⊗ C) (hw : w ≫ endsMap C = S.ι ≫ u)
    (r : D ⟶ (S : SSet)) (hr : r ≫ S.ι ≫ u = u)
    (H K : (S : SSet) ⊗ Δ[1] ⟶ (S : SSet))
    (h : endpoint _ 0 ≫ H = 𝟙 _) (k : endpoint _ 0 ≫ K = S.ι ≫ r)
    (e : endpoint _ 1 ≫ H = endpoint _ 1 ≫ K)
    (hH : H ≫ S.ι ≫ u = fst _ _ ≫ S.ι ≫ u)
    (hK : K ≫ S.ι ≫ u = fst _ _ ≫ S.ι ≫ u) :
    ∃ t : D ⟶ Arr C, t ≫ endsMap C = u ∧ S.ι ≫ t = w := by
  obtain ⟨d,da,db⟩ := moveSide S w u hw K hK 0 1 (r ≫ w)
    (by rw [Category.assoc,hw,hr]) (by rw [k,Category.assoc])
  obtain ⟨g,ga,gb⟩ := moveSide S w u hw H hH 1 0 d da (by rw [e,db])
  exact ⟨g,ga,by rw [gb,h,Category.id_comp]⟩

end LocalLift
namespace Incidence
open MotRelationsRank
variable {X J : SSet.{u}} {κ : Cardinal.{v}} (k : X ⟶ J)


def region (κ : Cardinal.{v}) (k : X ⟶ J) : (X ⊗ nerve (WithTop (Parts κ J))).Subcomplex where
  obj m := {z | ∀ s : Parts κ J, z.2.obj 0 ≤ ↑s → k.app _ z.1 ∈ (stage s).obj m}
  map {m l} θ := by
    intro z hz s hs
    change k.app _ (X.map θ z.1) ∈ _
    rw [NatTrans.naturality_apply]
    exact (stage s).map θ (hz s ((leOfHom (z.2.map (homOfLE (Fin.zero_le _)))).trans hs))

abbrev W (κ : Cardinal.{v}) (k : X ⟶ J) := (region κ k).toSSet
def proj (κ : Cardinal.{v}) (k : X ⟶ J) : W κ k ⟶ X := (region κ k).ι ≫ fst _ _

def Old {m} (p : (nerve (WithTop (Parts κ J))).obj m) : Prop := ∀ i, p.obj i ≠ ⊤

def side (κ : Cardinal.{v}) (k : X ⟶ J) (S : X.Subcomplex) : (W κ k).Subcomplex where
  obj m := {z | Old z.val.2 ∨ z.val.1 ∈ S.obj m}
  map {m l} θ := by
    intro z hz
    exact hz.imp (fun ho i => ho (θ.unop.toOrderHom i)) (fun hs => S.map θ hs)

def merge (reg : κ.IsRegular) (s t : Parts κ J) : Parts κ J :=
  ⟨t.val ∪ s.val,hasCardinalLT_union reg.aleph0_le t.property s.property⟩

def enlarge (reg : κ.IsRegular) (s : Parts κ J) : WithTop (Parts κ J) → WithTop (Parts κ J)
  | ⊤ => ⊤
  | (t : Parts κ J) =>
    WithTop.some (merge reg s t)

variable (reg : κ.IsRegular) (s : Parts κ J)

lemma large (t : WithTop (Parts κ J)) : t ≤ enlarge reg s t := by
  cases t with
  | top => exact le_rfl
  | coe t => apply WithTop.coe_le_coe.mpr; exact Set.subset_union_left

lemma contains (t : WithTop (Parts κ J)) : ↑s ≤ enlarge reg s t := by
  cases t with
  | top => exact le_top
  | coe t => apply WithTop.coe_le_coe.mpr; exact Set.subset_union_right

lemma enlargeMono : Monotone (enlarge reg s) := by
  intro t u h
  cases u with
  | top => exact le_top
  | coe u =>
    cases t with
    | top => exact False.elim (WithTop.not_top_le_coe u h)
    | coe t =>
      have htu : t ≤ u := WithTop.coe_le_coe.mp h
      apply WithTop.coe_le_coe.mpr
      exact Set.union_subset_union (show t.val ⊆ u.val from htu) le_rfl

lemma stays {t : WithTop (Parts κ J)} (h : t ≠ ⊤) : enlarge reg s t ≠ ⊤ := by
  cases t with
  | top => contradiction
  | coe t => exact WithTop.coe_ne_top

open LocalLift MotKan Comparison
variable {k} {n : ℕ} {x : Δ[n] ⟶ X} {S : X.Subcomplex}
abbrev Patch (κ : Cardinal.{v}) (k : X ⟶ J) (x : Δ[n] ⟶ X) := box (proj κ k) x
abbrev EdgeSet (κ : Cardinal.{v}) (k : X ⟶ J) (S : X.Subcomplex) (x : Δ[n] ⟶ X) :=
  rim (proj κ k) (side κ k S) x

variable (hs : Subcomplex.range (x ≫ k) ≤ stage s)
include hs in
lemma hasStage {m} (z : (Patch κ k x).obj m) :
    k.app _ z.val.1.val.1 ∈ (stage s).obj m := by
  have e : z.val.1.val.1 = x.app _ z.val.2 := z.property
  rw [e]
  exact hs _ ⟨z.val.2,rfl⟩

def replace {m} (z : (Patch κ k x).obj m) (p : (nerve (WithTop (Parts κ J))).obj m)
    (h : ∀ t : Parts κ J, p.obj 0 ≤ ↑t → k.app _ z.val.1.val.1 ∈ (stage t).obj m) :
    (Patch κ k x).obj m :=
  ⟨(⟨(z.val.1.val.1,p),h⟩,z.val.2),z.property⟩

def constant (s : Parts κ J) {m : SimplexCategoryᵒᵖ} : (nerve (WithTop (Parts κ J))).obj m :=
  (CategoryTheory.Functor.const _).obj (WithTop.some s)

def reset (hs : Subcomplex.range (x ≫ k) ≤ stage s) :
    Patch κ k x ⟶ (EdgeSet κ k S x : SSet) where
  app m := ↾fun z =>
    ⟨replace z (constant s)
        (fun t h => stage_mono (WithTop.coe_le_coe.mp (show (↑s : WithTop (Parts κ J)) ≤ ↑t from h)) _ (hasStage s hs z)),
      Or.inl (Or.inl (fun _ => WithTop.coe_ne_top))⟩
  naturality := by intros; ext z; rfl

variable (F : WithTop (Parts κ J) → WithTop (Parts κ J))

def slide (ok : ∀ {m} (z : (Patch κ k x).obj m) (t : Parts κ J),
    F (z.val.1.val.2.obj 0) ≤ ↑t → k.app _ z.val.1.val.1 ∈ (stage t).obj m)
    (old : ∀ i, i ≠ ⊤ → F i ≠ ⊤)
    (mf : Monotone F) (lf : F ≤ enlarge reg s) :
    (EdgeSet κ k S x : SSet) ⊗ Δ[1] ⟶ (EdgeSet κ k S x : SSet) where
  app m := ↾fun z =>
    ⟨replace z.1.val (interpolate F _ mf (enlargeMono reg s) lf z.1.val.val.1.val.2 z.2)
      (by
        intro t h
        apply ok z.1.val t
        dsimp only [interpolate] at h
        split_ifs at h
        · exact h
        · exact (lf _).trans h),
      (by
        rcases z.1.property with (h|h)|h
        · apply Or.inl; apply Or.inl
          intro i
          change (if stdSimplex.asOrderHom z.2 i = 0 then F _ else enlarge reg s _) ≠ ⊤
          split_ifs
          · exact old _ (h i)
          · exact stays reg s (h i)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)⟩
  naturality := by intros; ext z; rfl

variable {C : SSet.{u}}

lemma localExtension [C.Quasicategory] (reg : κ.IsRegular) (S : X.Subcomplex)
    (k : X ⟶ J) (x : Δ[n] ⟶ X)
    (w : (EdgeSet κ k S x : SSet) ⟶ Arr C) (u : X ⟶ C ⊗ C)
    (hw : w ≫ endsMap C = (EdgeSet κ k S x).ι ≫ first (proj κ k) x ≫ proj κ k ≫ u) :
    ∃ d : Patch κ k x ⟶ Arr C, d ≫ endsMap C = first (proj κ k) x ≫ proj κ k ≫ u ∧
      (EdgeSet κ k S x).ι ≫ d = w := by
  obtain ⟨⟨s,h⟩⟩ := support_nonempty (SSet.yonedaEquiv (x ≫ k)) reg
  have hs : Subcomplex.range (x ≫ k) ≤ stage s := by
    rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff]
    exact h
  let H := slide (k := k) (x := x) (S := S) reg s id
    (fun z => z.val.1.property) (fun _ h => h) monotone_id (large reg s)
  let K := slide (k := k) (x := x) (S := S) reg s (fun _ => ↑s)
    (fun z t ht => stage_mono (WithTop.coe_le_coe.mp ht) _ (hasStage s hs z))
    (fun _ _ => WithTop.coe_ne_top) monotone_const (contains reg s)
  apply deform _ w _ hw (reset s hs) _ H K
  all_goals rfl

theorem extend [C.Quasicategory] (reg : κ.IsRegular) (S : X.Subcomplex)
    (k : X ⟶ J) (w : (side κ k S : SSet) ⟶ Arr C) (u : X ⟶ C ⊗ C)
    (hw : w ≫ endsMap C = (side κ k S).ι ≫ proj κ k ≫ u) :
    ∃ d : W κ k ⟶ Arr C, d ≫ endsMap C = proj κ k ≫ u ∧ (side κ k S).ι ≫ d = w :=
  localToGlobal (proj κ k) hw (fun _ x v h => localExtension reg S k x v u h)

/-- The incidence simplicial set before adjoining the extra stage. -/
def lower (κ : Cardinal.{v}) (k : X ⟶ J) : (X ⊗ nerve (Parts κ J)).Subcomplex where
  obj m := {z | k.app _ z.1 ∈ (stage (z.2.obj 0)).obj m}
  map {m l} θ := by
    intro z hz
    change k.app _ (X.map θ z.1) ∈ (stage (z.2.obj (θ.unop.toOrderHom 0))).obj l
    rw [NatTrans.naturality_apply]
    exact stage_mono (leOfHom (z.2.map (homOfLE (Fin.zero_le _)))) _
      ((stage _).map θ hz)

abbrev Z (κ : Cardinal.{v}) (k : X ⟶ J) := (lower κ k).toSSet
def left (κ : Cardinal.{v}) (k : X ⟶ J) : Z κ k ⟶ X := (lower κ k).ι ≫ fst _ _
def right (κ : Cardinal.{v}) (k : X ⟶ J) : Z κ k ⟶ nerve (Parts κ J) :=
  (lower κ k).ι ≫ snd _ _

def embed (κ : Cardinal.{v}) (k : X ⟶ J) : Z κ k ⟶ W κ k where
  app m := ↾fun z => ⟨(z.val.1,(up _).app _ z.val.2),fun s h =>
    stage_mono (WithTop.coe_le_coe.mp
      (show (↑(z.val.2.obj 0) : WithTop (Parts κ J)) ≤ ↑s from h)) _ z.property⟩
  naturality := by intros; rfl

def down {m} (a : (nerve (WithTop (Parts κ J))).obj m) (h : Old a) :
    (nerve (Parts κ J)).obj m where
  obj i := (a.obj i).untop (h i)
  map {i j} e := homOfLE (by
    apply WithTop.coe_le_coe.mp
    simp only [WithTop.coe_untop]
    exact leOfHom (a.map e))

def unpack {m} (z : (W κ k).obj m) (h : Old z.val.2) : (Z κ k).obj m :=
  ⟨(z.val.1,down _ h),z.property _ (by
    change z.val.2.obj 0 ≤ ↑((z.val.2.obj 0).untop (h 0))
    rw [WithTop.coe_untop])⟩

lemma unpack_embed {m} (z : (Z κ k).obj m) (h) : unpack ((embed κ k).app _ z) h = z := by
  apply Subtype.ext
  exact Prod.ext rfl (nerve.ext_of_isThin (by funext i; rfl))

def atTop (κ : Cardinal.{v}) (k : X ⟶ J) : X ⟶ W κ k where
  app _ := ↾fun z => ⟨(z,(SSet.const (X := X) (tip (Parts κ J))).app _ z),
    fun s h => False.elim (WithTop.not_top_le_coe s h)⟩
  naturality := by intros; rfl

def climb (κ : Cardinal.{v}) (k : X ⟶ J) : Z κ k ⊗ Δ[1] ⟶ W κ k where
  app m := ↾fun z => ⟨(z.1.val.1,interpolate id (fun _ => ⊤) monotone_id monotone_const
    (fun _ => le_top) ((up _).app _ z.1.val.2) z.2),by
      intro t h
      dsimp only [interpolate,id] at h
      split_ifs at h
      · exact ((embed κ k).app _ z.1).property t h
      · exact False.elim (WithTop.not_top_le_coe t h)⟩
  naturality := by intros; rfl

lemma climb_start : endpoint _ 0 ≫ climb κ k = embed κ k := by ext m z; rfl
lemma climb_end : endpoint _ 1 ≫ climb κ k = left κ k ≫ atTop κ k := by ext m z; rfl

variable {E : SSet.{u}} (a : Z κ k ⟶ E) (b : (S : SSet) ⟶ E)
    (ab : ∀ {m} (z : (Z κ k).obj m) (h : z.val.1 ∈ S.obj m),
      a.app _ z = b.app _ ⟨_,h⟩)

open Classical in
def glueVal {m} (z : (side κ k S : SSet).obj m) : E.obj m :=
  if h : Old z.val.val.2 then a.app _ (unpack z.val h)
  else b.app _ ⟨_,show z.val.val.1 ∈ S.obj m from z.property.resolve_left h⟩

lemma glueOld {m} (z : (side κ k S : SSet).obj m) (h : Old z.val.val.2) :
    glueVal a b z = a.app _ (unpack z.val h) := dite_eq_left h

include ab in
lemma glueSide {m} (z : (side κ k S : SSet).obj m) (h : z.val.val.1 ∈ S.obj m) :
    glueVal a b z = b.app _ ⟨_,h⟩ := by
  by_cases ho : Old z.val.val.2
  · rw [glueOld a b z ho]
    exact ab (unpack z.val ho) h
  · exact dite_eq_right ho

def glue (ab : ∀ {m} (z : (Z κ k).obj m) (h : z.val.1 ∈ S.obj m),
      a.app _ z = b.app _ ⟨_,h⟩) : (side κ k S : SSet) ⟶ E where
  app _ := ↾fun z => glueVal a b z
  naturality := by
    intro m l φ
    apply ConcreteCategory.hom_ext
    intro z
    let y := (side κ k S : SSet).map φ z
    change glueVal a b y = E.map φ (glueVal a b z)
    rcases z.property with h|h
    · have ho : Old y.val.val.2 := fun i => h (φ.unop.toOrderHom i)
      rw [glueOld a b y ho,glueOld a b z h]
      exact NatTrans.naturality_apply a φ (unpack z.val h)
    · rw [glueSide a b ab y (S.map φ h),glueSide a b ab z h]
      exact NatTrans.naturality_apply b φ ⟨_,h⟩

/-- A family of arrows whose endpoints are pulled back from X descends
up to a homotopy with those endpoints fixed, relative to any subcomplex. -/
theorem descend [C.Quasicategory] (reg : κ.IsRegular) (u : X ⟶ C ⊗ C)
    (a : Z κ k ⟶ Arr C) (b : (S : SSet) ⟶ Arr C)
    (ha : a ≫ endsMap C = left κ k ≫ u) (hb : b ≫ endsMap C = S.ι ≫ u)
    (ab : ∀ {m} (z : (Z κ k).obj m) (h : z.val.1 ∈ S.obj m),
      a.app _ z = b.app _ ⟨_,h⟩) :
    ∃ (d : X ⟶ Arr C) (H : Z κ k ⊗ Δ[1] ⟶ Arr C),
      d ≫ endsMap C = u ∧ S.ι ≫ d = b ∧ endpoint _ 0 ≫ H = a ∧
      endpoint _ 1 ≫ H = left κ k ≫ d ∧ H ≫ endsMap C = fst _ _ ≫ left κ k ≫ u ∧
      ∀ {m} (z : (Z κ k ⊗ Δ[1]).obj m) (h : z.1.val.1 ∈ S.obj m),
        H.app _ z = b.app _ ⟨_,h⟩ := by
  have e : glue a b ab ≫ endsMap C = (side κ k S).ι ≫ proj κ k ≫ u := by
    apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext
    intro z
    change (endsMap C).app _ (glueVal a b z) = u.app _ z.val.val.1
    rcases z.property with h|h
    · rw [glueOld a b z h]
      have w := ConcreteCategory.congr_hom (NatTrans.congr_app ha m) (unpack z.val h)
      exact w
    · rw [glueSide a b ab z h]
      have w := ConcreteCategory.congr_hom (NatTrans.congr_app hb m) ⟨_,h⟩
      exact w
  obtain ⟨t,ht,gt⟩ := extend reg S k _ u e
  have onSide {m} (z : (W κ k).obj m) (h : z.val.1 ∈ S.obj m) :
      t.app _ z = b.app _ ⟨_,h⟩ := by
    let y : (side κ k S : SSet).obj m := ⟨z,Or.inr h⟩
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app gt m) y
    exact w.trans (glueSide a b ab y h)
  refine ⟨atTop κ k ≫ t,climb κ k ≫ t,?_,?_,?_,?_,?_,fun z h => onSide _ h⟩
  · rw [Category.assoc,ht]; rfl
  · apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; intro z
    exact onSide ((atTop κ k).app _ z.val) z.property
  · rw [← Category.assoc,climb_start]
    apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; intro z
    have h : Old ((embed κ k).app _ z).val.2 := fun _ => WithTop.coe_ne_top
    let y : (side κ k S : SSet).obj m := ⟨(embed κ k).app _ z,Or.inl h⟩
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app gt m) y
    exact w.trans ((glueOld a b y h).trans (congrArg (a.app _ ·) (unpack_embed z h)))
  · rw [← Category.assoc,climb_end,Category.assoc]
  · rw [Category.assoc,ht]; rfl

end Incidence
end GeoVolumeTwo.MotRelationsRankUnion
namespace GeoVolumeTwo.MotRelationsRankUnion
open Mot MotMappingCore Pointwise Comparison SSet MotKan MotMappingPointwise Border MonoidalClosed
open Mot.MappingCore Mot.MappingUniversal LocalLift MotFilteredCompactClosure MotRelationsRank

namespace Family
variable {C J K T U : SSet.{u}} {f : J ⟶ C}

abbrev obj (f : J ⟶ C) : cocones f ⟶ C := base (fixedDiagram f) (diagonal J C)
abbrev barMap (f : J ⟶ C) : cocones f ⟶ Arr (Mapping J C) :=
  leg (fixedDiagram f) (diagonal J C)

def lines (d : T ⟶ cocones f) := Border.swap (d ≫ barMap f)

lemma lineEnds (d : T ⟶ cocones f) :
    lines d ≫ src C = fst J T ≫ f ∧ lines d ≫ tgt C = snd J T ≫ d ≫ obj f := by
  have h := endsOf d
  unfold lines
  rw [src,tgt,swapEnd,swapEnd]
  constructor
  · refine (congrArg uncurry h.1).trans ?_
    rfl
  · refine (congrArg uncurry h.2).trans ?_
    change uncurry ((d ≫ obj f) ≫ curry (snd J C)) = _
    rw [uncurry_natural_left,uncurry_curry]; rfl

lemma packLines (f : J ⟶ C) (a : T ⟶ C) (d : J ⊗ T ⟶ Arr C)
    (s : d ≫ src C = fst _ _ ≫ f) (t : d ≫ tgt C = snd _ _ ≫ a) :
    ∃ z : T ⟶ cocones f, z ≫ obj f = a ∧ lines z = d := by
  obtain ⟨e,rfl⟩ := swapSurj d
  rw [src,swapEnd] at s
  rw [tgt,swapEnd] at t
  refine ⟨pack a e ?_ ?_,rfl,rfl⟩
  · apply uncurry_injective
    rw [s,fixedDiagram,name,uncurry_natural_left,uncurry_natural_left,uncurry_curry]; rfl
  · apply uncurry_injective
    rw [t,diagonal,uncurry_natural_left,uncurry_curry]; rfl

lemma ext {d e : T ⟶ cocones f} (h : d ≫ obj f = e ≫ obj f) (l : lines d = lines e) :
    d = e := over_ext h (swapInj l)

lemma preLines (d : T ⟶ cocones f) (i : U ⟶ T) :
    lines (i ≫ d) = (J ◁ i) ≫ lines d := by
  rw [lines,lines,Category.assoc,swapLeft]

lemma cutLines (d : T ⟶ cocones f) (i : K ⟶ J) :
    lines (d ≫ restrictCocone f i) = (i ▷ T) ≫ lines d := by
  unfold lines
  rw [Category.assoc]
  change Border.swap (d ≫ barMap f ≫ act ((pre i).app C)) = _
  rw [← Category.assoc, swapPre]

lemma constLines (c : Vertex (cocones f)) :
    (ρ_ J).inv ≫ lines (SSet.const (X := pt) c) = legs f c := by
  unfold lines
  rw [SSet.const_comp]
  apply uncurry_injective
  rw [uncurry_natural_left,Border.swap,uncurry_curry,legs,uncurry_curry,uncurry_natural_left]
  rfl

lemma legsPre (c : Vertex (cocones f)) (i : K ⟶ J) :
    legs _ ((restrictCocone f i).app _ c) = i ≫ legs f c := by
  rw [← constLines,← SSet.const_comp,cutLines,← constLines,← Category.assoc,← Category.assoc]
  rfl

lemma lineAt (d : Δ[1] ⟶ cocones f) (i : Fin 2) (c : Vertex (cocones f))
    (h : atVertex 1 i ≫ d = SSet.const c) :
    endpoint J i ≫ lines d = legs f c := by
  rw [← constLines,← h,preLines,← Category.assoc]
  rfl

lemma identify (d : pt ⟶ cocones f) (c : Vertex (cocones f))
    (e : d ≫ obj f = SSet.const (apex f c))
    (h : (ρ_ J).inv ≫ lines d = legs f c) : d = SSet.const c :=
  ext (e.trans (SSet.const_comp c (obj f)).symm)
    ((cancel_epi (ρ_ J).inv).mp (h.trans (constLines c).symm))

lemma endAt (d : Δ[1] ⟶ cocones f) (c : Vertex (cocones f)) (i : Fin 2)
    (e : atVertex 1 i ≫ d ≫ obj f = SSet.const (apex f c))
    (h : endpoint _ i ≫ lines d = legs f c) : atVertex 1 i ≫ d = SSet.const c := by
  apply identify _ _ (by rw [Category.assoc,e])
  rw [preLines,← Category.assoc]
  exact h

variable {A : SSet.{u}} {x y : Vertex A}

def route (a : Track x y) : Δ[1] ⟶ A := (ρ_ _).inv ≫ uncurry a.path

lemma routeEnd (a : Track x y) (i : Fin 2) (z : Vertex A)
    (h : a.path ≫ evalAt A 1 i = SSet.const z) :
    atVertex 1 i ≫ route a = SSet.const z := by
  rw [route,← Category.assoc,← h,← end_uncurry]; rfl

def track (d : Δ[1] ⟶ A) (s : atVertex 1 0 ≫ d = SSet.const x)
    (t : atVertex 1 1 ≫ d = SSet.const y) : Track x y where
  path := curry ((ρ_ _).hom ≫ d)
  start := by rw [src,← end_uncurry,uncurry_curry,← Category.assoc]; exact s
  finish := by rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc]; exact t

lemma routeTrack (d : Δ[1] ⟶ A) (s : atVertex 1 0 ≫ d = SSet.const x)
    (t : atVertex 1 1 ≫ d = SSet.const y) :
    route (track d s t) = d := by
  rw [route,track,uncurry_curry,Iso.inv_hom_id_assoc]

lemma projectEq {g : K ⟶ C} {a b : Vertex (cocones f)} {c d : Vertex (cocones g)}
    (r : Track a b) (s : Track c d) (h : route r ≫ obj f = route s ≫ obj g) :
    r.project = s.project := by
  change (obj f).app _ (SSet.yonedaEquiv (route r)) =
    (obj g).app _ (SSet.yonedaEquiv (route s))
  rw [← SSet.yonedaEquiv_comp,← SSet.yonedaEquiv_comp,h]

lemma packTrack (f : J ⟶ C) (y : Vertex (cocones f)) (u : Δ[1] ⟶ C)
    (hu : atVertex 1 1 ≫ u = SSet.const (apex f y))
    (d : J ⊗ Δ[1] ⟶ Arr C)
    (s : d ≫ src C = fst _ _ ≫ f) (t : d ≫ tgt C = snd _ _ ≫ u)
    (h : endpoint J 1 ≫ d = legs f y) :
    ∃ (x : Vertex (cocones f)) (r : Track x y),
      route r ≫ obj f = u ∧ lines (route r) = d := by
  obtain ⟨e,he,w⟩ := packLines f u d s t
  have k := endAt e y 1 (by rw [he,hu]) (by rw [w,h])
  refine ⟨_,track e (SSet.const_comp _ e) k,?_⟩
  erw [routeTrack]
  exact ⟨he,w⟩

end Family

namespace Incidence
open Family
variable {J C : SSet.{u}} {κ : Cardinal.{v}}
abbrev Cover (κ : Cardinal.{v}) (J : SSet.{u}) := Z κ (𝟙 J)
abbrev π (κ : Cardinal.{v}) (J : SSet.{u}) := left κ (𝟙 J)
abbrev P (κ : Cardinal.{v}) (J : SSet.{u}) := right κ (𝟙 J)

def shuffle (κ : Cardinal.{v}) (J : SSet.{u}) :
    Z κ (fst J Δ[1]) ⟶ Cover κ J ⊗ Δ[1] where
  app _ := ↾fun z => (⟨(z.val.1.1,z.val.2),z.property⟩,z.val.1.2)
  naturality := by intros; rfl

def enter (κ : Cardinal.{v}) (J : SSet.{u}) : Cover κ J ⟶ Z κ (fst J Δ[1]) where
  app m := ↾fun z => ⟨((z.val.1,stdSimplex.const 1 0 m),z.val.2),z.property⟩
  naturality := by intros; rfl

lemma sideEq {m} (z : (Z κ (fst J Δ[1])).obj m)
    (h : z.val.1 ∈ (Subcomplex.range (endpoint J 1)).obj m) :
    (shuffle κ J).app _ z = (endpoint (Cover κ J) 1).app _ ((shuffle κ J).app _ z).1 := by
  obtain ⟨y,hy⟩ := h
  have e := congrArg Prod.snd hy.symm
  exact Prod.ext rfl e

theorem descendRows [C.Quasicategory] (reg : κ.IsRegular)
    (u : J ⊗ Δ[1] ⟶ C ⊗ C) (a : Cover κ J ⊗ Δ[1] ⟶ Arr C) (b : J ⟶ Arr C)
    (ha : a ≫ endsMap C = (π κ J ▷ _) ≫ u)
    (hb : b ≫ endsMap C = endpoint J 1 ≫ u)
    (ab : endpoint _ 1 ≫ a = π κ J ≫ b) :
    ∃ (d : J ⊗ Δ[1] ⟶ Arr C) (H : Cover κ J ⊗ Δ[1] ⟶ Arr C),
      d ≫ endsMap C = u ∧ endpoint _ 1 ≫ d = b ∧
      endpoint _ 0 ≫ H = endpoint _ 0 ≫ a ∧
      endpoint _ 1 ≫ H = π κ J ≫ endpoint _ 0 ≫ d ∧
      H ≫ endsMap C = fst _ _ ≫ π κ J ≫ endpoint _ 0 ≫ u := by
  let S := Subcomplex.range (endpoint J 1)
  let t := S.ι ≫ fst J Δ[1]
  have ht : t ≫ endpoint J 1 = S.ι := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    obtain ⟨y,hy⟩ := z.property
    have e := congrArg Prod.snd hy
    exact Prod.ext rfl e
  have l : (shuffle κ J ≫ a) ≫ endsMap C = left κ (fst J Δ[1]) ≫ u := by
    rw [Category.assoc,ha]; rfl
  have r : (t ≫ b) ≫ endsMap C = S.ι ≫ u := by
    rw [Category.assoc,hb,← Category.assoc,ht]
  have join : ∀ {m} (z : (Z κ (fst J Δ[1])).obj m) (h : z.val.1 ∈ S.obj m),
      (shuffle κ J ≫ a).app _ z = (t ≫ b).app _ ⟨_,h⟩ := by
    intro m z h
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app ab m) ((shuffle κ J).app _ z).1
    exact (congrArg (a.app _ ·) (sideEq z h)).trans w
  obtain ⟨d,H,hd,hb',h0,h1,he,_⟩ := descend reg u _ _ l r join
  refine ⟨d,(enter κ J ▷ _) ≫ H,hd,?_,?_,?_,?_⟩
  · have g := congrArg ((Subcomplex.toRange (endpoint J 1)) ≫ ·) hb'
    exact g
  · rw [← Category.assoc]
    change (enter κ J ≫ endpoint _ 0) ≫ _ = _
    rw [Category.assoc,h0]; rfl
  · rw [← Category.assoc]
    change (enter κ J ≫ endpoint _ 1) ≫ _ = _
    rw [Category.assoc,h1]; rfl
  · rw [Category.assoc,he]; rfl

lemma endsData {A : SSet.{u}} (a : A ⟶ Arr C) (f g : A ⟶ C) :
    a ≫ endsMap C = ends f g ↔ a ≫ src C = f ∧ a ≫ tgt C = g := by
  constructor
  · intro h
    exact ⟨congrArg (· ≫ fst _ _) h,congrArg (· ≫ snd _ _) h⟩
  · intro h
    apply CartesianMonoidalCategory.hom_ext
    · exact h.1
    · exact h.2

lemma preEnds {A B : SSet.{u}} (a : A ⟶ B) (f g : B ⟶ C) :
    a ≫ ends f g = ends (a ≫ f) (a ≫ g) := rfl

lemma descendArrow [C.Quasicategory] (reg : κ.IsRegular)
    (f : J ⟶ C) (c : Vertex (cocones f)) (u : Δ[1] ⟶ C)
    (hu : atVertex 1 1 ≫ u = SSet.const (apex f c))
    (a : Cover κ J ⊗ Δ[1] ⟶ Arr C)
    (s : a ≫ src C = fst _ _ ≫ π κ J ≫ f)
    (t : a ≫ tgt C = snd _ _ ≫ u)
    (e : endpoint _ 1 ≫ a = π κ J ≫ legs f c) :
    ∃ (z : Vertex (cocones f)) (r : Track z c) (H : Cover κ J ⊗ Δ[1] ⟶ Arr C),
      route r ≫ obj f = u ∧ endpoint _ 0 ≫ H = endpoint _ 0 ≫ a ∧
      endpoint _ 1 ≫ H = π κ J ≫ legs f z ∧
      H ≫ endsMap C = (fst _ _ ≫ endpoint _ 0 ≫ a) ≫ endsMap C := by
  let v := ends (fst J Δ[1] ≫ f) (snd J Δ[1] ≫ u)
  have ha : a ≫ endsMap C = (π κ J ▷ Δ[1]) ≫ v :=
    (endsData a _ _).mpr ⟨s,t⟩
  have hb : legs f c ≫ endsMap C = endpoint J 1 ≫ v := by
    unfold v
    rw [preEnds (endpoint J 1),endsData]
    refine ⟨(legEnds f c).1,?_⟩
    have eq : endpoint J 1 ≫ snd J Δ[1] = toUnit _ ≫ atVertex 1 1 := rfl
    rw [← Category.assoc,eq,Category.assoc,hu,SSet.comp_const,(legEnds f c).2]
  obtain ⟨d,H,hd,ed,h0,h1,he⟩ := descendRows reg v a (legs f c) ha hb e
  obtain ⟨ds,dt⟩ := (endsData d _ _).mp hd
  obtain ⟨z,r,hr,hl⟩ := packTrack f c u hu d ds dt ed
  refine ⟨z,r,H,hr,h0,?_,?_⟩
  · rw [h1,← hl,lineAt _ _ _ (routeEnd r 0 z r.start)]
  · rw [he,Category.assoc (fst _ _) _ (endsMap C),Category.assoc (endpoint _ 0),ha]
    rfl

end Incidence

namespace Sheets
open Incidence Family
variable {A C J T U : SSet.{u}}
abbrev I := (Δ[1] : SSet.{u})
abbrev Bd := (∂Δ[1] : SSet.{u})

def run (a : A ⟶ Arr C) : A ⊗ I ⟶ C := (β_ _ _).hom ≫ uncurry a
def roll (a : A ⊗ I ⟶ C) : A ⟶ Arr C := curry ((β_ _ _).hom ≫ a)

lemma run_roll (a : A ⊗ I ⟶ C) : run (roll a) = a := by
  rw [run,roll,uncurry_curry]; rfl
lemma roll_run (a : A ⟶ Arr C) : roll (run a) = a := by
  apply uncurry_injective; rw [roll,run,uncurry_curry]; rfl
lemma run_inj {a b : A ⟶ Arr C} (h : run a = run b) : a = b :=
  uncurry_injective ((cancel_epi (β_ _ _).hom).mp h)
lemma runPre (f : T ⟶ A) (a : A ⟶ Arr C) : run (f ≫ a) = (f ▷ _) ≫ run a := by
  rw [run,run,uncurry_natural_left]; rfl
lemma runPost (a : A ⟶ Arr C) (f : C ⟶ J) : run (a ≫ act f) = run a ≫ f := by
  rw [run,run,act,uncurry_natural_right,Category.assoc]
lemma runEnd (a : A ⟶ Arr C) (i : Fin 2) : endpoint A i ≫ run a = a ≫ evalAt C 1 i := by
  rw [run,← end_uncurry,← Category.assoc]; rfl
lemma rollEnd (a : A ⊗ I ⟶ C) (i : Fin 2) : roll a ≫ evalAt C 1 i = endpoint A i ≫ a := by
  rw [← runEnd,run_roll]

def sides (a b : A ⊗ I ⟶ C) : (A ⊗ Bd) ⊗ I ⟶ C :=
  (α_ _ _ _).hom ≫ (_ ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ both a b

lemma sides0 (a b : A ⊗ I ⟶ C) : (ins _ 0 ▷ I) ≫ sides a b = a := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  rfl
lemma sides1 (a b : A ⊗ I ⟶ C) : (ins _ 1 ▷ I) ≫ sides a b = b := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  rfl

lemma epNaturality (f : A ⟶ T) (i : Fin 2) :
    f ≫ endpoint T i = endpoint A i ≫ (f ▷ I) := rfl

lemma epProj (j : Fin 2) : endpoint A j ≫ fst A I = 𝟙 A := rfl

lemma epInc (j : Fin 2) : ins A j ≫ (A ◁ ∂Δ[1].ι) = endpoint A j := rfl

lemma sidesExt {a b : (A ⊗ Bd) ⊗ I ⟶ C}
    (h : (ins A 0 ▷ I) ≫ a = (ins A 0 ▷ I) ≫ b)
    (k : (ins A 1 ▷ I) ≫ a = (ins A 1 ▷ I) ≫ b) : a = b := by
  have e : roll a = roll b := by
    apply both_ext
    · apply run_inj; rw [runPre,runPre,run_roll,run_roll,h]
    · apply run_inj; rw [runPre,runPre,run_roll,run_roll,k]
  exact (run_roll _).symm.trans ((congrArg run e).trans (run_roll _))

lemma sidesEq (a b : A ⊗ I ⟶ C) (p : C ⟶ T) (w : A ⊗ I ⟶ C)
    (h : a ≫ p = (fst A I ≫ endpoint _ 0 ≫ w) ≫ p)
    (k : b ≫ p = (fst A I ≫ endpoint _ 1 ≫ w) ≫ p) :
    sides a b ≫ p = (fst _ I ≫ (A ◁ ∂Δ[1].ι) ≫ w) ≫ p := by
  have l (i) : (ins A i ▷ I) ≫ fst _ _ = fst A I ≫ ins A i := rfl
  apply sidesExt
  · rw [← Category.assoc,sides0,h,← Category.assoc (ins _ _ ▷ _),← Category.assoc (ins _ _ ▷ _),l,
      Category.assoc (fst _ _) (ins _ _),← Category.assoc (ins _ _),epInc]
  · rw [← Category.assoc,sides1,k,← Category.assoc (ins _ _ ▷ _),← Category.assoc (ins _ _ ▷ _),l,
      Category.assoc (fst _ _) (ins _ _),← Category.assoc (ins _ _),epInc]

lemma endpointSides {E : SSet.{u}} (G : (A ⊗ I) ⊗ I ⟶ E)
    (F : (A ⊗ Bd) ⊗ I ⟶ E) (r : ((A ◁ ∂Δ[1].ι) ▷ I) ≫ G = F) (j : Fin 2) :
    endpoint A j ≫ endpoint _ 1 ≫ G = endpoint _ 1 ≫ (ins A j ▷ I) ≫ F := by
  rw [← epInc,Category.assoc,← Category.assoc (A ◁ _),epNaturality,
    Category.assoc,r,← Category.assoc,epNaturality,Category.assoc]

lemma adjustAux {E B : SSet.{u}} (p : E ⟶ B)
    (mv : ∀ (i : A ⊗ Bd ⟶ A ⊗ I) [Mono i] (d : A ⊗ I ⟶ E) (w : (A ⊗ Bd) ⊗ I ⟶ E),
      endpoint _ 0 ≫ w = i ≫ d → w ≫ p = (fst _ _ ≫ i ≫ d) ≫ p →
      ∃ t : (A ⊗ I) ⊗ I ⟶ E, (i ▷ I) ≫ t = w ∧ t ≫ p = (fst _ _ ≫ d) ≫ p)
    (w H : A ⊗ I ⟶ E)
    (hw : endpoint _ 1 ≫ w = endpoint _ 0 ≫ H)
    (he : H ≫ p = (fst _ _ ≫ endpoint _ 0 ≫ H) ≫ p) :
    ∃ d : A ⊗ I ⟶ E, endpoint _ 0 ≫ d = endpoint _ 0 ≫ w ∧
      endpoint _ 1 ≫ d = endpoint _ 1 ≫ H ∧ d ≫ p = w ≫ p := by
  let i := A ◁ ∂Δ[1].ι
  let B := fst A I ≫ endpoint _ 0 ≫ w
  let F := sides B H
  have l : endpoint _ 0 ≫ F = i ≫ w := by
    unfold i
    apply both_ext
    · rw [← Category.assoc,epNaturality,Category.assoc,sides0,← Category.assoc (ins _ _),epInc]
      unfold B; rw [← Category.assoc,epProj,Category.id_comp]
    · rw [← Category.assoc,epNaturality,Category.assoc,sides1,← Category.assoc,epInc,hw]
  have e : F ≫ p = (fst _ _ ≫ i ≫ w) ≫ p :=
    sidesEq B H p w rfl (by rw [hw,he])
  have : Mono i := (tensorLeft A).map_mono ∂Δ[1].ι
  obtain ⟨G,r,t⟩ := mv i w F l e
  refine ⟨endpoint _ 1 ≫ G,?_,?_,?_⟩
  · rw [endpointSides G F r,sides0]
    unfold B; rw [← Category.assoc,epProj,Category.id_comp]
  · rw [endpointSides G F r,sides1]
  · rw [Category.assoc,t,Category.assoc,← Category.assoc,epProj,Category.id_comp]

lemma adjust [C.Quasicategory] (w H : A ⊗ I ⟶ Arr C)
    (hw : endpoint _ 1 ≫ w = endpoint _ 0 ≫ H)
    (he : H ≫ endsMap C = (fst _ _ ≫ endpoint _ 0 ≫ H) ≫ endsMap C) :
    ∃ d : A ⊗ I ⟶ Arr C, endpoint _ 0 ≫ d = endpoint _ 0 ≫ w ∧
      endpoint _ 1 ≫ d = endpoint _ 1 ≫ H ∧ d ≫ endsMap C = w ≫ endsMap C := by
  exact adjustAux (endsMap C) (fun i _ d v => move i 0 d v) w H hw he

lemma stillGood [C.Quasicategory] (f : T ⟶ C) :
    Good ((Pointwise.flip T C 1).symm (still f)) := by
  apply detect
  intro j
  rw [eval_flip,← SSet.const_comp,stillPre,SSet.const_comp,still,uncurry_curry]
  rw [SSet.comp_const,SSet.comp_const]
  have eq (x : Vertex C) : SSet.yonedaEquiv (SSet.const (X := Δ[1]) x) = C.σ 0 x := by
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ 0).op x
    have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact @Subsingleton.elim (Fin 1) _ _ _
    rw [h]
  rw [eq]; exact goodConstant _ _

open Mot.MappingUniversal.Square in
lemma extendSquare [C.Quasicategory] (i : U ⟶ T) [Mono i] (a b : T ⟶ Arr C)
    (w : U ⊗ I ⟶ Arr C) (h : a ≫ tgt C = b ≫ src C)
    (s : w ≫ src C = fst _ _ ≫ i ≫ a ≫ src C)
    (t : w ≫ tgt C = (i ▷ I) ≫ run b)
    (hw : endpoint _ 0 ≫ w = i ≫ a) :
    ∃ v : T ⊗ I ⟶ Arr C, v ≫ src C = fst _ _ ≫ a ≫ src C ∧
      v ≫ tgt C = run b ∧ endpoint _ 0 ≫ v = a ∧ (i ▷ I) ≫ v = w := by
  let z := roll w
  let l := still (a ≫ src C)
  have zs : z ≫ act (src C) = i ≫ l := by
    apply run_inj
    rw [runPost,run_roll,s,stillPre,still,run,uncurry_curry]
    rfl
  have zt : z ≫ act (tgt C) = i ≫ b := by
    apply run_inj
    rw [runPost,run_roll,t,runPre]
  have za : z ≫ src _ = i ≫ a := (rollEnd w 0).trans hw
  obtain ⟨v,va,vb,hv⟩ := liftSpine i a b (tri z 0) h ((bottom z).trans za)
    ((Square.right z).trans zt)
  obtain ⟨u,ul,ud,hu⟩ := liftLeft i l (v ≫ edgeRestriction C 1) (tri z 1)
    (by rw [(faceEnds v).1,va]; exact stillEnd _ 0) (stillGood _)
    ((Square.left z).trans zs) (by rw [← Category.assoc,hv,seam])
  obtain ⟨d,dv,du⟩ := Square.glue v u ud.symm
  have dl : d ≫ act (src C) = l := by rw [← Square.left,du,ul]
  have dr : d ≫ act (tgt C) = b := by rw [← Square.right,dv,vb]
  have da : d ≫ src _ = a := by rw [← bottom,dv,va]
  have dz : i ≫ d = z := by
    apply Square.ext <;> rw [triPre]
    · rw [dv,hv]
    · rw [du,hu]
  refine ⟨run d,?_,by rw [← runPost,dr],(runEnd d 0).trans da,?_⟩
  · rw [← runPost,dl]; unfold l; rw [still,run,uncurry_curry]; rfl
  · rw [← runPre,dz,run_roll]

variable {κ : Cardinal.{v}} {f : J ⟶ C} {g : nerve (Parts κ J) ⟶ C}
    {α : Cover κ J ⟶ Arr C} {c : Vertex (cocones f)} {b b' : Vertex (cocones g)}

structure Linked (α : Cover κ J ⟶ Arr C) (c : Vertex (cocones f))
    (b : Vertex (cocones g)) : Prop where
  source : α ≫ src C = π κ J ≫ f
  target : α ≫ tgt C = P κ J ≫ g
  tip : apex f c = apex g b
  square : ∃ w : Cover κ J ⊗ I ⟶ Arr C, endpoint _ 0 ≫ w = α ∧
    endpoint _ 1 ≫ w = π κ J ≫ legs f c ∧
    w ≫ src C = fst _ _ ≫ π κ J ≫ f ∧ w ≫ tgt C = run (P κ J ≫ legs g b)

lemma epPre (j : A ⟶ T) (i : Fin 2) :
    endpoint A i ≫ (j ▷ I) = j ≫ endpoint T i := rfl

lemma epFst (j : Fin 2) (a : A ⟶ T) :
    endpoint A j ≫ fst _ _ ≫ a = a := rfl

instance monoEp (A : SSet.{u}) (j : Fin 2) : Mono (endpoint A j) :=
  mono_of_mono_fac (show endpoint A j ≫ fst _ _ = 𝟙 A from rfl)

lemma cube [C.Quasicategory] (l : Linked α c b) (r : Track b' b) :
    ∃ (a w : Cover κ J ⊗ I ⟶ Arr C),
      a ≫ src C = fst _ _ ≫ π κ J ≫ f ∧
      a ≫ tgt C = snd _ _ ≫ route r ≫ obj g ∧
      endpoint _ 1 ≫ a = π κ J ≫ legs f c ∧
      endpoint _ 0 ≫ w = α ∧ endpoint _ 1 ≫ w = endpoint _ 0 ≫ a ∧
      w ≫ src C = fst _ _ ≫ π κ J ≫ f ∧ w ≫ tgt C = run (P κ J ≫ legs g b') := by
  obtain ⟨v,v0,v1,vs,vt⟩ := l.square
  let d := (P κ J ▷ I) ≫ lines (route r)
  have ds : d ≫ src C = fst _ _ ≫ P κ J ≫ g := by
    unfold d; rw [Category.assoc,(lineEnds _).1]; rfl
  have dt : d ≫ tgt C = snd _ _ ≫ route r ≫ obj g := by
    unfold d; rw [Category.assoc,(lineEnds _).2]; rfl
  have d0 : endpoint _ 0 ≫ d = P κ J ≫ legs g b' := by
    unfold d
    rw [← Category.assoc,epPre,Category.assoc,lineAt _ 0 _ (routeEnd r 0 b' r.start)]
  have d1 : endpoint _ 1 ≫ d = P κ J ≫ legs g b := by
    unfold d
    rw [← Category.assoc,epPre,Category.assoc,lineAt _ 1 _ (routeEnd r 1 b r.finish)]
  let y := fst (Cover κ J) I ≫ α
  have ys : y ≫ src C = fst _ _ ≫ π κ J ≫ f := by unfold y; rw [Category.assoc,l.source]
  obtain ⟨V,Vl,Vr,V0,V1⟩ := extendSquare (endpoint _ 1) y d v
    (by unfold y; rw [ds,Category.assoc,l.target])
    (by rw [ys,epFst,vs]) (by rw [← runPre,d1,vt]) (by rw [v0]; rfl)
  refine ⟨endpoint _ 1 ≫ V,(endpoint _ 0 ▷ I) ≫ V,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Category.assoc,Vl,epFst,ys]
  · rw [Category.assoc,Vr,runEnd]; exact dt
  · rw [← Category.assoc,← epPre,Category.assoc,V1,v1]
  · rw [← Category.assoc,epPre,Category.assoc,V0]; rfl
  · rw [← Category.assoc,epPre,Category.assoc]
  · rw [Category.assoc,Vl,ys]; rfl
  · rw [Category.assoc,Vr,← runPre,d0]

theorem Linked.descend [C.Quasicategory] (reg : κ.IsRegular)
    (l : Linked α c b) (r : Track b' b) :
    ∃ z : Vertex (cocones f), Linked α z b' ∧ ∃ t : Track z c, t.project = r.project := by
  obtain ⟨a,w,s,t,e,w0,w1,ws,wt⟩ := cube l r
  have hu : atVertex 1 1 ≫ route r ≫ obj g = SSet.const (apex f c) := by
    rw [← Category.assoc,routeEnd r 1 b r.finish,SSet.const_comp,l.tip]; rfl
  obtain ⟨z,v,H,hv,h0,h1,he⟩ := descendArrow reg f c _ hu a s t e
  have tipEq : apex f z = apex g b' := by
    have k := congrArg (atVertex 1 0 ≫ ·) hv
    rw [← Category.assoc,← Category.assoc,routeEnd v 0 z v.start,routeEnd r 0 b' r.start,
      SSet.const_comp,SSet.const_comp] at k
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app k (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex,constVertex] at h
    exact h
  obtain ⟨D,d0,d1,dd⟩ := adjust w H (w1.trans h0.symm) (by rw [h0]; exact he)
  refine ⟨z,⟨l.source,l.target,tipEq,D,d0.trans w0,d1.trans h1,?_,?_⟩,v,projectEq v r hv⟩
  · exact (endsEq.mp dd 0).trans ws
  · exact (endsEq.mp dd 1).trans wt

end Sheets
end GeoVolumeTwo.MotRelationsRankUnion
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
namespace GeoVolumeTwo.MotRelationsRankUnion
open Mot MotMappingCore Pointwise Comparison SSet MotKan MotMappingPointwise Border
open Mot.MappingCore Mot.MappingUniversal LocalLift MotFilteredCompactClosure MotRelationsRank

namespace Section
open Family Incidence Sheets
variable {J C T : SSet.{u}} {κ : Cardinal.{v}}
abbrev N (κ : Cardinal.{v}) (J : SSet.{u}) := nerve (Parts κ J)
abbrev Plus (κ : Cardinal.{v}) (J : SSet.{u}) := nerve (WithTop (Parts κ J))
abbrev D (f : J ⟶ C) (s : Parts κ J) := cocones ((stage s).ι ≫ f)

abbrev upper (s : Parts κ J) := Square.upper s
abbrev U (s : Parts κ J) := Square.U s
abbrev inc {s t : Parts κ J} (h : s ≤ t) := Square.inc h
abbrev sub {s t : Parts κ J} (h : s ≤ t) := Subcomplex.homOfLE (stage_mono h)
abbrev res (f : J ⟶ C) {s t : Parts κ J} (h : s ≤ t) : D f t ⟶ D f s :=
  restrictCocone ((stage t).ι ≫ f) (sub h)

def block (s : Parts κ J) : (stage s).toSSet ⊗ U s ⟶ Cover κ J where
  app _ := ↾fun z => ⟨(z.1.val,z.2.val),stage_mono (show s ≤ z.2.val.obj 0 from z.2.property) _ z.1.property⟩
  naturality := by intros; rfl

def tile (s : Parts κ J) (T : SSet.{u}) :
    (stage s).toSSet ⊗ (U s ⊗ T) ⟶ Cover κ J ⊗ T :=
  (α_ _ _ _).inv ≫ block s ▷ T

lemma tileNat {s t : Parts κ J} (h : s ≤ t) (T : SSet.{u}) :
    (sub h ▷ _) ≫ tile t T = (_ ◁ (inc h ▷ T)) ≫ tile s T := rfl

lemma tileExt {a b : Cover κ J ⊗ T ⟶ C}
    (h : ∀ s, tile s T ≫ a = tile s T ≫ b) : a = b := by
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext; intro z
  let s := z.1.val.2.obj 0
  let y : ((stage s).toSSet ⊗ (U s ⊗ T)).obj m :=
    (⟨z.1.val.1,z.1.property⟩,⟨z.1.val.2,le_refl s⟩,z.2)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h s) m) y

lemma blockExt {a b : Cover κ J ⟶ C}
    (h : ∀ s, block s ≫ a = block s ≫ b) : a = b := by
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext; intro z
  let s := z.val.2.obj 0
  let y : ((stage s).toSSet ⊗ U s).obj m :=
    (⟨z.val.1,z.property⟩,⟨z.val.2,le_refl s⟩)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h s) m) y

def Compatible (f : J ⟶ C) (a : ∀ s : Parts κ J, U s ⊗ T ⟶ D f s) :=
  ∀ {s t : Parts κ J} (h : s ≤ t), (inc h ▷ T) ≫ a s = a t ≫ res f h

variable {f : J ⟶ C} {a : ∀ s : Parts κ J, U s ⊗ T ⟶ D f s}

variable {E : SSet.{u}}
def Agrees (m : ∀ s : Parts κ J, (stage s).toSSet ⊗ (U s ⊗ T) ⟶ E) :=
  ∀ {s t : Parts κ J} (h : s ≤ t),
    (_ ◁ (inc h ▷ T)) ≫ m s = (sub h ▷ _) ≫ m t

def paste (a : ∀ s : Parts κ J, (stage s).toSSet ⊗ (U s ⊗ T) ⟶ E) (ha : Agrees a) :
    Cover κ J ⊗ T ⟶ E where
  app m := ↾fun z => (a (z.1.val.2.obj 0)).app _
    (⟨z.1.val.1,z.1.property⟩,⟨z.1.val.2,le_refl (z.1.val.2.obj 0)⟩,z.2)
  naturality := by
    intro m l φ
    apply ConcreteCategory.hom_ext
    intro z
    let s := z.1.val.2.obj 0
    let p := (N κ J).map φ z.1.val.2
    let t := p.obj 0
    have h : s ≤ t := leOfHom (z.1.val.2.map (homOfLE (Fin.zero_le _)))
    let y : ((stage s).toSSet ⊗ (U s ⊗ T)).obj m :=
      (⟨z.1.val.1,z.1.property⟩,⟨z.1.val.2,le_refl s⟩,z.2)
    let r : ((stage s).toSSet ⊗ (U t ⊗ T)).obj l :=
      ((stage s).toSSet.map φ y.1,⟨p,le_refl t⟩,T.map φ z.2)
    have w := ha h
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app w l) r
    exact eq.symm.trans (NatTrans.naturality_apply (a s) φ y)

lemma pasteTile {a : ∀ s : Parts κ J, (stage s).toSSet ⊗ (U s ⊗ T) ⟶ E} (ha : Agrees a) (s : Parts κ J) :
    tile s T ≫ paste a ha = a s := by
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext; intro z
  let t := z.2.1.val.obj 0
  have h : s ≤ t := z.2.1.property
  let r : ((stage s).toSSet ⊗ (U t ⊗ T)).obj m :=
    (z.1,⟨z.2.1.val,le_refl t⟩,z.2.2)
  have w := ha h
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app w m) r
  exact eq.symm

lemma linesAgree (ha : Compatible f a) : Agrees (fun i => lines (a i)) := by
  intro s t h
  refine (preLines (a s) (inc h ▷ T)).symm.trans ?_
  exact (congrArg (fun z : U t ⊗ T ⟶ D f s => lines z) (ha h)).trans (cutLines (a t) (sub h))

def combine (a : ∀ s : Parts κ J, U s ⊗ T ⟶ D f s) (ha : Compatible f a) :=
  paste (fun i => lines (a i)) (linesAgree ha)

lemma combineTile (ha : Compatible f a) (s : Parts κ J) :
    tile s T ≫ combine a ha = lines (a s) := pasteTile (linesAgree ha) s

def sweep (κ : Cardinal.{v}) (J : SSet.{u}) : N κ J ⊗ I ⟶ Plus κ J :=
  (_ ◁ (ρ_ I).inv) ≫ (conePrism (Parts κ J)).val

lemma sweep0 : endpoint _ 0 ≫ sweep κ J = up _ := by ext m z i; rfl
lemma sweep1 : endpoint _ 1 ≫ sweep κ J = SSet.const (tip _) := by ext m z i; rfl


variable (c : Vertex (cocones f))
    (d : ∀ s : Parts κ J, Vertex (D f s))
    (q : Plus κ J ⟶ (stages f c d).total)
    (hq : q ≫ (stages f c d).proj = 𝟙 _)

lemma chainEq (hq : q ≫ (stages f c d).proj = 𝟙 _) {m} (z : (Plus κ J).obj m) :
    (q.app _ z : (stages f c d).Cell m).p = z := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hq m) z
  exact h

def travel (s : Parts κ J) : U s ⊗ I ⟶ Plus κ J :=
  ((upper s).ι ▷ I) ≫ sweep κ J

include hq in
lemma starts (s : Parts κ J) {m} (z : (U s ⊗ I).obj m) :
    (↑s : WithTop (Parts κ J)) ≤
      (q.app _ ((travel s).app _ z) : (stages f c d).Cell m).p.obj 0 := by
  rw [chainEq c d q hq]
  change (↑s : WithTop (Parts κ J)) ≤
    if stdSimplex.asOrderHom z.2 0 = 0 then ↑(z.1.val.obj 0) else ⊤
  split
  · exact WithTop.coe_le_coe.mpr z.1.property
  · exact le_top

def reading {L : Type u} [PartialOrder L] (F : System L) (q : T ⟶ F.total) (s : L)
    (hs : ∀ {m} (z : T.obj m), s ≤ (q.app _ z : F.Cell m).p.obj 0) : T ⟶ F.D s where
  app _ := ↾fun z => System.readAt _ _ (hs z)
  naturality := by
    intro m l φ
    apply ConcreteCategory.hom_ext; intro z
    have eq : q.app _ (T.map φ z) = (q.app _ z : F.Cell m).reindex φ :=
      NatTrans.naturality_apply q φ z
    suffices h : ∀ w : s ≤ (q.app _ (T.map φ z) : F.Cell l).p.obj 0,
        System.readAt (q.app _ (T.map φ z)) _ w =
          (F.D s).map φ (System.readAt _ _ (hs z)) from h (hs _)
    rw [eq]; intro w
    exact (System.readNat φ _ _ (hs z) w).symm

def fromQ (hq : q ≫ (stages f c d).proj = 𝟙 _) (s : Parts κ J) : U s ⊗ I ⟶ D f s :=
  reading (stages f c d) (travel s ≫ q) ↑s (fun z => starts c d q hq s z)

include hq in
lemma fromQCompat : Compatible f (fromQ c d q hq) := by
  intro s t h
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  let y : (stages f c d).Cell m := q.app _ ((travel t).app _ z)
  exact (y.compat (𝟙 _) (WithTop.coe_le_coe.mpr h) (starts c d q hq t z)).symm

include hq in
lemma fromQApex (s : Parts κ J) :
    fromQ c d q hq s ≫ obj _ = travel s ≫ q ≫ apexDiagram f c d := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  let y : (stages f c d).Cell m := q.app _ ((travel s).app _ z)
  have h := starts c d q hq s z
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app (pullApex f c d h) m)
    (System.readAt y _ le_rfl)
  exact (congrArg ((apexMap f c d ↑s).app m ·) (y.compat (𝟙 _) h le_rfl).symm).trans w

lemma ofLeg {A : SSet.{u}} (g : A ⟶ C) (x : Vertex C) (e : A ⟶ Arr C)
    (s : e ≫ src C = g) (t : e ≫ tgt C = SSet.const x) :
    ∃ b : Vertex (cocones g), apex _ b = x ∧ legs _ b = e := by
  obtain ⟨d,h,l⟩ := packLines g (SSet.const (X := pt) x) (fst _ _ ≫ e)
    (by rw [Category.assoc,s]) (by rw [Category.assoc,t,SSet.comp_const,SSet.comp_const])
  let b : Vertex (cocones g) := d.app _ PUnit.unit
  have db : SSet.const (X := pt) b = d := by
    unfold b
    rw [← SSet.const_comp,show (SSet.const (X := pt) (Y := pt) PUnit.unit) = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  refine ⟨b,?_,?_⟩
  · have w := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex] at w; exact w
  · rw [← constLines,db,l]; rfl

lemma combineEnd {a : ∀ s : Parts κ J, U s ⊗ I ⟶ D f s} (h : Compatible f a)
    (s : Parts κ J) (i : Fin 2) :
    block s ≫ endpoint _ i ≫ combine a h = lines (endpoint _ i ≫ a s) := by
  rw [preLines,← combineTile h]
  rfl

lemma combineEnds {a : ∀ s : Parts κ J, U s ⊗ I ⟶ D f s} (h : Compatible f a)
    (G : N κ J ⊗ I ⟶ C)
    (hg : ∀ s, a s ≫ obj _ = ((upper s).ι ▷ I) ≫ G) :
    combine a h ≫ src C = fst _ _ ≫ π κ J ≫ f ∧
      combine a h ≫ tgt C = (P κ J ▷ I) ≫ G := by
  constructor
  · apply tileExt; intro s
    rw [← Category.assoc,combineTile,(lineEnds _).1]; rfl
  · apply tileExt; intro s
    rw [← Category.assoc,combineTile,(lineEnds _).2,hg]; rfl

lemma restrictedConst (c : Vertex (cocones f)) (s : Parts κ J) :
    lines (SSet.const (X := U s) ((restrictCocone f (stage s).ι).app _ c)) =
      block s ≫ π κ J ≫ legs f c := by
  have e : SSet.const (X := U s) c = toUnit _ ≫ SSet.const (X := pt) c :=
    (SSet.comp_const _ _).symm
  rw [← SSet.const_comp,cutLines,e,preLines,← constLines]; rfl

lemma readAtVertex {L : Type u} [PartialOrder L] (F : System L) (y : Vertex F.total)
    (s : L) (h : s ≤ y.p.obj 0) :
    System.readAt y s h = (F.res h).app _ (F.v _) := by
  rw [← System.readVertex y _ rfl]
  exact (y.compat (𝟙 _) h le_rfl).symm

lemma readConst {L : Type u} [PartialOrder L] (F : System L) (y : Vertex F.total)
    (s : L) (h : s ≤ y.p.obj 0) (r : T ⟶ F.total) (e : r = SSet.const y)
    (hr : ∀ {m} (z : T.obj m), s ≤ (r.app _ z : F.Cell m).p.obj 0) :
    reading F r s hr = SSet.const ((F.res h).app _ (F.v _)) := by
  subst r
  rw [← readAtVertex F y s h]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  exact (System.readNat (SimplexCategory.const m.unop ⦋0⦌ 0).op y s h (hr z)).symm

include hq in
lemma fromQEnd (s : Parts κ J) : endpoint _ 1 ≫ fromQ c d q hq s =
    SSet.const ((restrictCocone f (stage s).ι).app _ c) := by
  let y : Vertex (stages f c d).total := q.app _ (tip _)
  have e : endpoint _ 1 ≫ travel s ≫ q = SSet.const y := by
    rw [travel,Category.assoc,← Category.assoc,epPre,Category.assoc,← Category.assoc _ (sweep _ _),
      sweep1,SSet.const_comp,SSet.comp_const]
  have hy : y.p.obj 0 = ⊤ := by unfold y; rw [chainEq c d q hq]; rfl
  have h : (↑s : WithTop (Parts κ J)) ≤ y.p.obj 0 := by rw [hy]; exact le_top
  have l := readConst (stages f c d) y _ h _ e
    (fun z => starts c d q hq s ((endpoint _ 1).app _ z))
  have aux (t : WithTop (Parts κ J)) (ht : t = ⊤) (w : ↑s ≤ t) :
      ((stages f c d).res w).app _ ((stages f c d).v t) =
        (restrictCocone f (stage s).ι).app _ c := by subst t; rfl
  rw [aux _ hy h] at l
  exact l

abbrev origin (s : Parts κ J) := Square.origin s

include hq in
lemma fromQStart (s : Parts κ J) :
    (endpoint _ 0 ≫ fromQ c d q hq s).app _ (origin s) = d s := by
  let z := (endpoint _ 0).app _ (origin s)
  let y : Vertex (stages f c d).total := q.app _ ((travel s).app _ z)
  have h : (↑s : WithTop (Parts κ J)) = y.p.obj 0 := by unfold y; rw [chainEq c d q hq]; rfl
  exact System.readVertex y _ h

variable {c} {g : N κ J ⟶ C}
abbrev restrictV (f : J ⟶ C) (s : Parts κ J) (c : Vertex (cocones f)) :=
  (restrictCocone f (stage s).ι).app _ c

/-- The stage cocones along a path of apices. The bottom legs agree on
the incidence simplicial set and the final cocones come by restriction. -/
structure Rows (α : Cover κ J ⟶ Arr C) (c : Vertex (cocones f)) (v : N κ J ⊗ I ⟶ C) where
  row : ∀ s : Parts κ J, U s ⊗ I ⟶ D f s
  compat : Compatible f row
  line : ∀ s, lines (endpoint _ 0 ≫ row s) = block s ≫ α
  final : ∀ s, endpoint _ 1 ≫ row s = SSet.const (restrictV f s c)
  top : ∀ s : Parts κ J, row s ≫ obj ((stage s).ι ≫ f) = ((upper s).ι ▷ I) ≫ v

abbrev Strip (α : Cover κ J ⟶ Arr C) (c : Vertex (cocones f)) (b : Vertex (cocones g)) :=
  Rows α c (Sheets.run (legs g b))

include hq in
theorem initialStrip :
    ∃ (g : N κ J ⟶ C) (α : Cover κ J ⟶ Arr C) (b : Vertex (cocones g)),
      (∀ j : Vertex (N κ J), g.app _ j = apex _ (d (j.obj 0))) ∧
      Linked α c b ∧ ∃ R : Strip α c b, ∀ s, (endpoint _ 0 ≫ R.row s).app _ (origin s) = d s := by
  let G := q ≫ apexDiagram f c d
  let g : N κ J ⟶ C := up _ ≫ G
  let e := sweep κ J ≫ G
  have ht : G.app _ (tip _) = apex f c := apexDiagramVertex f c d hq (tip _)
  obtain ⟨b,hb,lb⟩ := ofLeg g (apex f c) (roll e)
    (by rw [src,rollEnd]; unfold e; rw [← Category.assoc,sweep0])
    (by rw [tgt,rollEnd]; unfold e; rw [← Category.assoc,sweep1,SSet.const_comp,ht])
  have eq : Sheets.run (legs g b) = e := by rw [lb,run_roll]
  have H : Compatible f (fromQ c d q hq) := fromQCompat c d q hq
  let w := combine _ H
  let α := endpoint _ 0 ≫ w
  have tops (s) : fromQ c d q hq s ≫ obj _ = ((upper s).ι ▷ I) ≫ e := by
    rw [fromQApex,travel,Category.assoc]
  obtain ⟨ws,wt⟩ := combineEnds H e tops
  have w1 : endpoint _ 1 ≫ w = π κ J ≫ legs f c := by
    apply blockExt; intro s
    unfold w
    rw [combineEnd H,fromQEnd,restrictedConst]
  have l : Linked α c b := by
    refine ⟨?_,?_,hb.symm,w,rfl,w1,ws,?_⟩
    · unfold α w; rw [Category.assoc,ws,epFst]
    · unfold α w; unfold e at wt
      rw [Category.assoc,wt,← Category.assoc,epPre,Category.assoc,
        ← Category.assoc (endpoint _ 0),sweep0]
    · rw [runPre,eq]; exact wt
  let R : Strip α c b := ⟨fromQ c d q hq,H,fun s => (combineEnd H s 0).symm,fromQEnd c d q hq,
      fun s => by rw [eq]; exact tops s⟩
  exact ⟨g,α,b,fun j => apexDiagramVertex f c d hq ((up _).app _ j),l,R,fromQStart c d q hq⟩

variable {α : Cover κ J ⟶ Arr C} {b : Vertex (cocones g)}

lemma packCompatible {v : N κ J ⊗ I ⟶ C} {w : Cover κ J ⊗ I ⟶ Arr C}
    {a : ∀ s : Parts κ J, U s ⊗ I ⟶ D f s}
    (ha : ∀ s, a s ≫ obj _ = ((upper s).ι ▷ I) ≫ v)
    (hl : ∀ s, lines (a s) = tile s I ≫ w) : Compatible f a := by
  intro s t h
  apply Family.ext
  · rw [Category.assoc,ha]
    change _ = a t ≫ obj ((stage t).ι ≫ f)
    rw [ha]; rfl
  · rw [preLines,hl]
    refine Eq.trans ?_ (cutLines (a t) (sub h)).symm
    rw [hl,← Category.assoc,← Category.assoc,tileNat]

lemma spanOfLinked (l : Linked α c b) : Nonempty (Strip α c b) := by
  obtain ⟨w,w0,w1,ws,wt⟩ := l.square
  have h (s : Parts κ J) : ∃ a : U s ⊗ I ⟶ D f s,
      a ≫ obj _ = ((upper s).ι ▷ I) ≫ Sheets.run (legs g b) ∧ lines a = tile s I ≫ w := by
    apply packLines
    · rw [Category.assoc,ws]; rfl
    · rw [Category.assoc,wt,runPre]; rfl
  choose a ha hl using h
  refine ⟨⟨a,packCompatible ha hl,?_,?_,ha⟩⟩
  · intro s
    rw [preLines,hl,← w0]; rfl
  · intro s
    apply Family.ext
    · rw [Category.assoc,ha,← Category.assoc,epPre,Category.assoc,runEnd]
      change (upper s).ι ≫ legs g b ≫ tgt C = _
      rw [(legEnds _ _).2,SSet.comp_const,← l.tip,SSet.const_comp]
      rfl
    · rw [preLines,hl,restrictV,restrictedConst,← w1]; rfl

lemma Strip.apexStart (R : Strip α c b) (s : Parts κ J) :
    (endpoint _ 0 ≫ R.row s) ≫ obj _ = (upper s).ι ≫ g := by
  rw [Category.assoc,R.top,← Category.assoc,epPre,Category.assoc,runEnd]
  exact congrArg ((upper s).ι ≫ ·) (legEnds g b).1

lemma Strip.start {z : Vertex (cocones f)} {b' : Vertex (cocones g)}
    (R : Strip α c b) (R' : Strip α z b') (s : Parts κ J) :
    endpoint _ 0 ≫ R.row s = endpoint _ 0 ≫ R'.row s :=
  Family.ext ((Strip.apexStart R s).trans (Strip.apexStart R' s).symm)
    ((R.line s).trans (R'.line s).symm)

/-- The same stage system as before, now without the extra top element. -/
def stageSystem (f : J ⟶ C) (d : ∀ s : Parts κ J, Vertex (D f s)) :
    System (Parts κ J) where
  D := D f
  res := res f
  one s := restrictId ((stage s).ι ≫ f)
  comp {_ _ k} h l := restrictComp ((stage k).ι ≫ f) (sub l) (sub h)
  v := d

variable {z : Vertex (cocones f)} {b' : Vertex (cocones g)}

/-- The common initial row, constant in the comparison direction. -/
def front (R : Strip α c b) (s : Parts κ J) : U s ⊗ I ⟶ D f s :=
  fst _ _ ≫ endpoint _ 0 ≫ R.row s

lemma frontCompat (R : Strip α c b) : Compatible f (front R) := by
  intro s t h
  exact congrArg (fun a => (fst (U t) I ≫ endpoint _ 0) ≫ a) (R.compat h)

/-- Restrict a path of cocones over the original diagram to every stage. -/
def back (r : Track c z) (s : Parts κ J) : U s ⊗ I ⟶ D f s :=
  snd _ _ ≫ route r ≫ restrictCocone f (stage s).ι

lemma backCompat (r : Track c z) : Compatible f (κ := κ) (back r) := by
  intro s t h
  exact congrArg (fun a => (snd (U t) I ≫ route r) ≫ a)
    (restrictComp f (stage t).ι (sub h)).symm

lemma backEnd (r : Track c z) (s : Parts κ J) (i : Fin 2) (x : Vertex (cocones f))
    (h : r.path ≫ evalAt _ 1 i = SSet.const x) :
    endpoint _ i ≫ back r s = SSet.const (restrictV f s x) := by
  change toUnit (U s) ≫ (atVertex 1 i ≫ route r) ≫ restrictCocone f (stage s).ι = _
  rw [routeEnd r i x h,SSet.const_comp,SSet.comp_const]

/-- Every chain belongs to the upper set of its first vertex. -/
lemma upperExt {a b : N κ J ⊗ I ⟶ C}
    (h : ∀ s : Parts κ J, ((upper s).ι ▷ I) ≫ a = ((upper s).ι ▷ I) ≫ b) : a = b := by
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext; intro x
  let s := x.1.obj 0
  let y : (U s ⊗ I).obj m := (⟨x.1,le_refl s⟩,x.2)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h s) m) y

/-- The two rows supply the left and right sides of a square. At the
origin of each upper set the front side is the chosen colimit. -/
lemma comparisonSquare (fill : Expected.fillSquare.{u}) [C.Quasicategory]
    (R : Strip α c b) (R' : Strip α z b')
    (hd : ∀ s, IsColimit _ (d s))
    (start : ∀ s, (endpoint _ 0 ≫ R.row s).app _ (origin s) = d s)
    (r : Track c z) :
    ∃ w : (N κ J ⊗ I) ⊗ I ⟶ C,
      (endpoint _ 0 ▷ I) ≫ w = Sheets.run (legs g b) ∧
      (endpoint _ 1 ▷ I) ≫ w = Sheets.run (legs g b') ∧
      endpoint _ 0 ≫ w = fst _ _ ≫ g ∧
      endpoint _ 1 ≫ w = snd _ _ ≫ route r ≫ obj f := by
  have init (s : Parts κ J) (k : Fin 2) (y : Vertex (D f s)) :
      Contractible (mappingSpace ((Square.ep _ k ≫ front R s).app _ (origin s)) y) := by
    change Contractible (mappingSpace ((endpoint _ 0 ≫ R.row s).app _ (origin s)) y)
    rw [start]
    exact hd s y
  obtain ⟨w,hw⟩ := fill (stageSystem f d) (E := C)
    (fun s => obj ((stage s).ι ≫ f)) (fun _ => rfl) (fun _ => pathsQuasi _ _)
    R.row R'.row (front R) (back r)
    R.compat R'.compat (frontCompat R) (backCompat r)
    (fun _ => rfl)
    (fun s => (R.final s).trans (backEnd r s 0 c r.start).symm)
    (fun s => (Strip.start R R' s).symm)
    (fun s => (R'.final s).trans (backEnd r s 1 z r.finish).symm) init
  refine ⟨w,upperExt ?_,upperExt ?_,upperExt ?_,upperExt ?_⟩
  · intro s
    exact (hw s).1.trans (R.top s)
  · intro s
    exact (hw s).2.1.trans (R'.top s)
  · intro s
    exact (hw s).2.2.1.trans (congrArg (fst (U s) I ≫ ·) (Strip.apexStart R s))
  · intro s
    exact (hw s).2.2.2

/-- A square of legs with the given endpoint rows gives a path in the
cocone category with precisely the specified path of apices. -/
lemma trackOfSquare {K : SSet.{u}} {g : K ⟶ C} {b b' : Vertex (cocones g)}
    (r : Track c z) (e : apex f c = apex g b) (e' : apex f z = apex g b')
    (w : (K ⊗ I) ⊗ I ⟶ C)
    (a : (endpoint _ 0 ▷ I) ≫ w = Sheets.run (legs g b))
    (a' : (endpoint _ 1 ▷ I) ≫ w = Sheets.run (legs g b'))
    (s : endpoint _ 0 ≫ w = fst _ _ ≫ g)
    (t : endpoint _ 1 ≫ w = snd _ _ ≫ route r ≫ obj f) :
    ∃ v : Track b b', r.project = v.project := by
  obtain ⟨u,hu,hl⟩ := packLines g (route r ≫ obj f) (roll w)
    (by rw [src,rollEnd,s]) (by rw [tgt,rollEnd,t])
  have h₀ := endAt u b 0
    (by rw [hu,← Category.assoc,routeEnd r 0 c r.start,SSet.const_comp,← e]; rfl)
    (by rw [hl]; apply run_inj; rw [runPre,run_roll,a])
  have h₁ := endAt u b' 1
    (by rw [hu,← Category.assoc,routeEnd r 1 z r.finish,SSet.const_comp,← e']; rfl)
    (by rw [hl]; apply run_inj; rw [runPre,run_roll,a'])
  refine ⟨track u h₀ h₁,projectEq _ _ ?_⟩
  rw [routeTrack,hu]

lemma extendTrack [C.Quasicategory] (fill : Expected.fillSquare.{u})
    (l : Linked α c b) (l' : Linked α z b') (R : Strip α c b)
    (hd : ∀ s, IsColimit _ (d s))
    (start : ∀ s, (endpoint _ 0 ≫ R.row s).app _ (origin s) = d s)
    (r : Track c z) : ∃ v : Track b b', r.project = v.project := by
  obtain ⟨R'⟩ := spanOfLinked l'
  obtain ⟨w,a,a',s,t⟩ := comparisonSquare d fill R R' hd start r
  exact trackOfSquare r l.tip l'.tip w a a' s t

end Section

open Section Sheets

/-- For a chosen colimit of the assembled diagram, descend a comparison
from it to the original colimit problem. Extend the reverse comparison
over the square of stage cocones, preserving its apex edge. -/
theorem unions_conditional (fill : Expected.fillSquare.{u}) :
    MotRelationsRank.Expected.unions.{u,v} := by
  intro C hC κ reg _ J hJ f c hc d hd
  obtain ⟨μ,hμ⟩ := hC.1
  have : C.Quasicategory := hμ.1
  have : Small.{v} (Parts κ J) := by unfold Parts; infer_instance
  obtain ⟨q,hq⟩ := coherent f c d hc hd
  obtain ⟨g,α,b,hg,l,R,start⟩ := initialStrip (c := c) d q hq
  refine ⟨g,hg,b,?_,l.tip.symm⟩
  obtain ⟨b',hb'⟩ := hC.2 _ (nerveSize (Parts κ J)) g
  exact compare f c hc b b' hb' (fun z => Linked α z b')
    (Linked.descend reg l) (fun _ l' => extendTrack d fill l l' R hd start)

end GeoVolumeTwo.MotRelationsRankUnion

universe v8_closure_909c57700c5eef02_u0 v8_closure_909c57700c5eef02_u1
theorem _root_.«GeoVolumeTwo».«MotRelationsRankUnion».«unions» : _root_.«GeoVolumeTwo».«MotRelationsRank».«Expected».«unions».{v8_closure_909c57700c5eef02_u0, v8_closure_909c57700c5eef02_u1} :=
  @_root_.«GeoVolumeTwo».«MotRelationsRankUnion».«unions_conditional».{v8_closure_909c57700c5eef02_u0, v8_closure_909c57700c5eef02_u1} (@_root_.«GeoVolumeTwo».«MotRelationsRankUnion».«System».«fillSquare».{v8_closure_909c57700c5eef02_u0})
