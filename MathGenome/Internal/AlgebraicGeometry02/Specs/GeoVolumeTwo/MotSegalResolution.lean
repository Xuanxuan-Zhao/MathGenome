import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalDiagrams

open CategoryTheory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalLocality
open Mot MotCategoriesComparison Weighted
variable {A B C T U : SSet.{u}}
namespace Triangle
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

variable (a : Relations.Arrow C) (z : Vertex C)
abbrev start := C.δ 1 a
abbrev stop := C.δ 0 a
abbrev edge := Named (SSet.yonedaEquiv.symm a)
end Triangle
open Strict MonoidalClosed MonoidalCategory SSet.HomotopyCategory
attribute [local instance] uliftCategory

abbrev Diagrams := SimplexCategoryᵒᵖ ⥤ SSet.{u}
namespace Extension
open SimplexCategory

variable {n : ℕ} {W : SSet.{u}}

/-- A vertical subcomplex at every horizontal degree, stable under reindexing. -/
structure Domain (Y : Diagrams.{u}) where
  part (k : SimplexCategory) : (Y.obj (op k)).Subcomplex
  stable {k l : SimplexCategory} (a : k ⟶ l) {m : SimplexCategoryᵒᵖ}
    {x : (Y.obj (op l)).obj m} : x ∈ (part l).obj m →
      (Y.map a.op).app m x ∈ (part k).obj m
open Limits
open MonoidalCategory CartesianMonoidalCategory

def CylinderGood {A B : SSet.{u}} (p : A ⟶ B) : Prop :=
  ∀ {W : SSet.{u}} (b : B ⟶ W) (c : A ⊗ Δ[1] ⟶ W), IsPushout p ι₀ b c →
    anodyneExtensions (ι₁ ≫ c)


/-- External product of the discrete weight with a parameter simplicial set. -/
def external (A T : SSet.{u}) : Diagrams.{u} where
  obj k := Strict.disc (A.obj k) ⊗ T
  map a := ((weight A).map a) ▷ T
  map_id := by intros; rw [CategoryTheory.Functor.map_id,id_whiskerRight]; rfl
  map_comp := by intros; rw [CategoryTheory.Functor.map_comp,comp_whiskerRight]; rfl

def horiz (i : A ⟶ B) (T : SSet.{u}) : external A T ⟶ external B T where
  app k := (weightMap i).app k ▷ T
  naturality := by
    intro k l a
    ext m x
    apply Prod.ext
    · exact NatTrans.naturality_apply i a x.1
    · rfl

def vert (A : SSet.{u}) (j : T ⟶ U) : external A T ⟶ external A U where
  app k := Strict.disc (A.obj k) ◁ j
  naturality := by intros; rfl

abbrev prescribedBox (i : A ⟶ B) (j : T ⟶ U) :=
  pushout (horiz i T) (vert A j)

def boxMap (i : A ⟶ B) (j : T ⟶ U) : prescribedBox i j ⟶ external B U :=
  pushout.desc (vert B j) (horiz i U) (show horiz i T ≫ vert B j = vert A j ≫ horiz i U from rfl)

end Extension

namespace Crossing
variable {i : A ⟶ B} {n m l d : SimplexCategory} {k k' : SimplexCategoryᵒᵖ}

/-- Collapse the 01 side of the triangle. -/
abbrev cut : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0

def Input (i : A ⟶ B) (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌)
    (a : Index l) :=
  {x : B.obj (F.obj a) // t.toOrderHom a = 0 → ∃ y, i.app _ y = x}

variable {F : Index l ⥤ SimplexCategoryᵒᵖ} {t : l ⟶ ⦋2⦌} {a b c : Index l}
    {s u r : Flag l m}

def carry (h : a ≤ b) (x : Input i F t a) : Input i F t b :=
  ⟨B.map (F.map (homOfLE h)) x.val,fun hb => by
    obtain ⟨y,hy⟩ := x.property (le_antisymm ((t.toOrderHom.monotone h).trans_eq hb)
      (Fin.zero_le _))
    exact ⟨A.map (F.map (homOfLE h)) y,by rw [NatTrans.naturality_apply,hy]⟩⟩

lemma leEnds (h : Admissible a b s) : a ≤ b := ((h.2 0).2.2 (h.2 0).1).2


/-- The projected time samples the greatest lower vertex at each flag stage. -/
def lowerVertices (p : l ⟶ ⦋1⦌) (S : Set (Index l)) := {x ∈ S | p.toOrderHom x = 0}

theorem timeExists (p : l ⟶ ⦋1⦌) (h : Admissible a b s) (e : p.toOrderHom a = 0) :
    ∃ v : m ⟶ l, ∀ j, IsGreatest (lowerVertices p (s j)) (v.toOrderHom j) := by
  classical
  have ex (j : Index m) : ∃ x, IsGreatest (lowerVertices p (s j)) x := by
    let S := lowerVertices p (s j)
    obtain ⟨x,hx,hm⟩ := S.toFinset.exists_max_image id
      ⟨a,Set.mem_toFinset.mpr ⟨(h.2 j).1,e⟩⟩
    exact ⟨x,Set.mem_toFinset.mp hx,fun y hy => hm y (Set.mem_toFinset.mpr hy)⟩
  choose f hf using ex
  have mono : Monotone f := fun j k w => (hf k).2 ⟨h.1 w (hf j).1.1,(hf j).1.2⟩
  exact ⟨SimplexCategory.Hom.mk ⟨f,mono⟩,hf⟩

def flagTime (p : l ⟶ ⦋1⦌) (h : Admissible a b s) (e : p.toOrderHom a = 0) :=
  (timeExists p h e).choose

lemma time_spec (p : l ⟶ ⦋1⦌) (h : Admissible a b s) (e : p.toOrderHom a = 0) (j : Index m) :
    IsGreatest (lowerVertices p (s j)) ((flagTime p h e).toOrderHom j) :=
  (timeExists p h e).choose_spec j

lemma time_image (p : l ⟶ ⦋1⦌) (f : d ⟶ l) {a b : Index d} {s : Flag d m}
    (h : Admissible a b s) (e : (f ≫ p).toOrderHom a = 0) :
    flagTime p (admissible_image f h) e = flagTime (f ≫ p) h e ≫ f := by
  ext j : 3
  have w := time_spec (f ≫ p) h e j
  apply (time_spec p (admissible_image f h) e j).unique
  refine ⟨⟨Set.mem_image_of_mem _ w.1.1,w.1.2⟩,?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,ex⟩
  exact f.toOrderHom.monotone (w.2 ⟨hx,ex⟩)

lemma time_union (p : l ⟶ ⦋1⦌) (h : Admissible a b s) (g : Admissible b c u)
    (d : Admissible a c r) (w : ∀ j, r j = s j ∪ u j) (e : p.toOrderHom a = 0) :
    (∀ v : p.toOrderHom b = 0, flagTime p d e = flagTime p g v) ∧
    (p.toOrderHom b = 1 → flagTime p d e = flagTime p h e) := by
  constructor
  · intro v
    ext j : 3
    have q := time_spec p g v j
    apply (time_spec p d e j).unique
    rw [w]
    refine ⟨⟨Or.inr q.1.1,q.1.2⟩,?_⟩
    rintro x ⟨hx|hx,ex⟩
    · exact le_trans ((h.2 j).2.2 hx).2 (q.2 ⟨(g.2 j).1,v⟩)
    · exact q.2 ⟨hx,ex⟩
  · intro v
    ext j : 3
    have q := time_spec p h e j
    apply (time_spec p d e j).unique
    rw [w]
    refine ⟨⟨Or.inl q.1.1,q.1.2⟩,?_⟩
    rintro x ⟨hx|hx,ex⟩
    · exact q.2 ⟨hx,ex⟩
    · have bad := p.toOrderHom.monotone ((g.2 j).2.2 hx).1
      rw [v,ex] at bad
      exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) bad)

/-- A generator of a crossing action, with the upper output transported to k. -/
structure Record (i : A ⟶ B) (n : SimplexCategory) (k : SimplexCategoryᵒᵖ)
    (m : SimplexCategory) where
  l : SimplexCategory
  F : Index l ⥤ SimplexCategoryᵒᵖ
  t : l ⟶ ⦋2⦌
  time : l ⟶ n
  a : Index l
  b : Index l
  s : Flag l m
  h : Admissible a b s
  lo : (t ≫ cut).toOrderHom a = 0
  hi : (t ≫ cut).toOrderHom b = 1
  x : Input i F t a
  out : F.obj b ⟶ k

namespace Record
variable (z : Record i n k m)
def restrict (α : d ⟶ m) : Record i n k d :=
  ⟨z.l,z.F,z.t,z.time,z.a,z.b,z.s ∘ α.toOrderHom,
    ⟨z.h.1.comp α.toOrderHom.monotone,fun _ => z.h.2 _⟩,z.lo,z.hi,z.x,z.out⟩

def post (v : k ⟶ k') : Record i n k' m := {z with out := z.out ≫ v}

def project : (Extension.external B (stdSimplex.obj n) |>.obj k).obj (op m) :=
  (B.map (z.F.map (homOfLE (leEnds z.h)) ≫ z.out) z.x.val,
    stdSimplex.objEquiv.symm (flagTime (z.t ≫ cut) z.h z.lo ≫ z.time))

lemma project_restrict (α : d ⟶ m) :
    (z.restrict α).project =
      ((Extension.external B (stdSimplex.obj n)).obj k).map α.op z.project := by
  apply Prod.ext
  · rfl
  · apply stdSimplex.objEquiv.injective
    change flagTime _ (z.restrict α).h _ ≫ z.time =
      α ≫ flagTime (z.t ≫ cut) z.h z.lo ≫ z.time
    rw [← Category.assoc]
    congr 1
    ext j : 3
    exact (time_spec _ (z.restrict α).h _ j).unique (time_spec _ z.h z.lo _)

lemma project_post (v : k ⟶ k') :
    (z.post v).project =
      ((Extension.external B (stdSimplex.obj n)).map v).app (op m) z.project := by
  apply Prod.ext
  · dsimp only [Record.project,post]
    rw [← Category.assoc,Functor.map_comp]; rfl
  · rfl

end Record

/-- Simplicial reindexing and the two composition laws with a non-crossing flag. -/
inductive Ident (i : A ⟶ B) (n : SimplexCategory) (k : SimplexCategoryᵒᵖ)
    (m : SimplexCategory) : Record i n k m → Record i n k m → Prop where
  | reindex {l d : SimplexCategory} (F : Index l ⥤ SimplexCategoryᵒᵖ)
      (t : l ⟶ ⦋2⦌) (p : l ⟶ n) (f : d ⟶ l)
      {a b : Index d} {s : Flag d m} (h : Admissible a b s)
      (lo : ((f ≫ t) ≫ cut).toOrderHom a = 0) (hi : ((f ≫ t) ≫ cut).toOrderHom b = 1)
      (x : Input i F t (f.toOrderHom a)) (v : F.obj (f.toOrderHom b) ⟶ k) :
      Ident i n k m
        ⟨d,f.toOrderHom.toFunctor ⋙ F,f ≫ t,f ≫ p,a,b,s,h,lo,hi,x,v⟩
        ⟨l,F,t,p,_,_,_,admissible_image f h,lo,hi,x,v⟩
  | before {l : SimplexCategory} (F : Index l ⥤ SimplexCategoryᵒᵖ)
      (t : l ⟶ ⦋2⦌) (p : l ⟶ n)
      {a b c : Index l} {s u r : Flag l m}
      (h : Admissible a b s) (g : Admissible b c u) (d : Admissible a c r)
      (w : ∀ j, r j = s j ∪ u j)
      (lo : (t ≫ cut).toOrderHom a = 0) (mi : (t ≫ cut).toOrderHom b = 0)
      (hi : (t ≫ cut).toOrderHom c = 1) (x : Input i F t a) (v : F.obj c ⟶ k) :
      Ident i n k m ⟨l,F,t,p,a,c,r,d,lo,hi,x,v⟩
        ⟨l,F,t,p,b,c,u,g,mi,hi,carry (leEnds h) x,v⟩
  | after {l : SimplexCategory} (F : Index l ⥤ SimplexCategoryᵒᵖ)
      (t : l ⟶ ⦋2⦌) (p : l ⟶ n)
      {a b c : Index l} {s u r : Flag l m}
      (h : Admissible a b s) (g : Admissible b c u) (d : Admissible a c r)
      (w : ∀ j, r j = s j ∪ u j)
      (lo : (t ≫ cut).toOrderHom a = 0) (mi : (t ≫ cut).toOrderHom b = 1)
      (hi : (t ≫ cut).toOrderHom c = 1) (x : Input i F t a) (v : F.obj c ⟶ k) :
      Ident i n k m ⟨l,F,t,p,a,c,r,d,lo,hi,x,v⟩
        ⟨l,F,t,p,a,b,s,h,lo,mi,x,F.map (homOfLE (leEnds g)) ≫ v⟩

namespace Ident
variable {x y : Record i n k m}

lemma restrict (h : Ident i n k m x y) (α : d ⟶ m) :
    Ident i n k d (x.restrict α) (y.restrict α) := by
  cases h with
  | reindex F t p f h lo hi x v =>
    exact .reindex F t p f (s := _ ∘ α.toOrderHom)
      ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩ lo hi x v
  | before F t p h g d w lo mi hi x v =>
    exact .before F t p (s := _ ∘ α.toOrderHom)
      ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩
      ⟨g.1.comp α.toOrderHom.monotone,fun _ => g.2 _⟩
      ⟨d.1.comp α.toOrderHom.monotone,fun _ => d.2 _⟩ (fun _ => w _) lo mi hi x v
  | after F t p h g d w lo mi hi x v =>
    exact .after F t p (u := _ ∘ α.toOrderHom)
      ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩
      ⟨g.1.comp α.toOrderHom.monotone,fun _ => g.2 _⟩
      ⟨d.1.comp α.toOrderHom.monotone,fun _ => d.2 _⟩ (fun _ => w _) lo mi hi x v

lemma post (h : Ident i n k m x y) (w : k ⟶ k') :
    Ident i n k' m (x.post w) (y.post w) := by
  cases h with
  | reindex F t p f h lo hi x v => exact .reindex F t p f h lo hi x (v ≫ w)
  | before F t p h g d e lo mi hi x v => exact .before F t p h g d e lo mi hi x (v ≫ w)
  | after F t p h g d e lo mi hi x v =>
    simp only [Record.post, Category.assoc]
    exact .after F t p h g d e lo mi hi x (v ≫ w)

lemma project (h : Ident i n k m x y) : x.project = y.project := by
  cases h with
  | reindex F t p f h lo hi x v =>
    apply Prod.ext
    · rfl
    · dsimp only [Record.project]
      exact congrArg stdSimplex.objEquiv.symm ((Category.assoc _ f p).symm.trans
        (congrArg (· ≫ p) (time_image (t ≫ cut) f h lo).symm))
  | before F t p h g d e lo mi hi x v =>
    apply Prod.ext
    · dsimp only [Record.project,carry]
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← Category.assoc,← Functor.map_comp]
      rfl
    · dsimp only [Record.project]
      rw [(time_union _ h g d e lo).1 mi]
  | after F t p h g d e lo mi hi x v =>
    apply Prod.ext
    · dsimp only [Record.project]
      rw [← Category.assoc,← Functor.map_comp]
      rfl
    · dsimp only [Record.project]
      rw [(time_union _ h g d e lo).2 mi]
end Ident

def column (i : A ⟶ B) (n : SimplexCategory) (k : SimplexCategoryᵒᵖ) : SSet.{u} where
  obj m := Quot (Ident i n k m.unop)
  map α := ↾fun z => Quot.map (fun x => x.restrict α.unop) (fun _ _ h => h.restrict _) z
  map_id := by
    intro m
    ext z
    induction z using Quot.ind with
    | _ x => rfl
  map_comp := by
    intro m l d a b
    ext z
    induction z using Quot.ind with
    | _ x => rfl

def transport (i : A ⟶ B) (n : SimplexCategory) (v : k ⟶ k') :
    column i n k ⟶ column i n k' where
  app _ := ↾fun z => Quot.map (fun x => x.post v) (fun _ _ h => h.post v) z
  naturality := by
    intro m l α
    ext z
    induction z using Quot.ind with
    | _ x => rfl

def resolution (i : A ⟶ B) (n : SimplexCategory) : Diagrams.{u} where
  obj := column i n
  map := transport i n
  map_id := by
    intro k
    ext m z
    induction z using Quot.ind with
    | _ x =>
      change Quot.mk _ (x.post (𝟙 k)) = Quot.mk _ x
      simp [Record.post]
  map_comp := by
    intro k l d a b
    ext m z
    induction z using Quot.ind with
    | _ x =>
      change Quot.mk _ (x.post (a ≫ b)) = Quot.mk _ ((x.post a).post b)
      simp [Record.post]

def projection (i : A ⟶ B) (n : SimplexCategory) :
    resolution i n ⟶ Extension.external B (stdSimplex.obj n) where
  app k :=
    { app m := ↾fun z => Quot.lift Record.project (fun _ _ h => h.project) z
      naturality := by
        intro m l a
        ext z
        induction z using Quot.ind with
        | _ x => exact x.project_restrict a.unop }
  naturality := by
    intro k l a
    ext m z
    induction z using Quot.ind with
    | _ x => exact x.project_post a


/-- The active part of a flag lies between the last lower and first upper
vertices of its smallest set. Both endpoints are retained. -/
def Active (p : l ⟶ ⦋1⦌) (s : Flag l m) (j : Index l) : Prop :=
  (∃ a, j ∈ s a) ∧ (∀ b ∈ s 0, p.toOrderHom b = 0 → b ≤ j) ∧
    (∀ b ∈ s 0, p.toOrderHom b = 1 → j ≤ b)

variable {p : l ⟶ ⦋1⦌}

lemma cross_le {x y : Index l} (hx : p.toOrderHom x = 0) (hy : p.toOrderHom y = 1) :
    x ≤ y := by
  by_contra! e
  have := p.toOrderHom.monotone e.le
  rw [hx,hy] at this
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) this

lemma active_last (h : Admissible a b s) (lo : p.toOrderHom a = 0) (j : Index m) :
    Active p s ((flagTime p h lo).toOrderHom j) := by
  have w := time_spec p h lo j
  exact ⟨⟨j,w.1.1⟩,fun _ hx e => w.2 ⟨h.1 (Fin.zero_le _) hx,e⟩,
    fun _ _ e => cross_le w.1.2 e⟩

lemma active_restrict (h : Admissible a b s) (f : d ⟶ m) {j : Index l}
    (e : Active p (s ∘ f.toOrderHom) j) : Active p s j := by
  obtain ⟨⟨i,hi⟩,v,w⟩ := e
  exact ⟨⟨_,hi⟩,fun _ hx => v _ (h.1 (Fin.zero_le _) hx),
    fun _ hx => w _ (h.1 (Fin.zero_le _) hx)⟩

lemma active_image (f : d ⟶ l) {s : Flag d m} {j : Index d}
    (h : Active (f ≫ p) s j) : Active p (imageFlag f s) (f.toOrderHom j) := by
  obtain ⟨⟨i,v⟩,a,b⟩ := h
  refine ⟨⟨i,Set.mem_image_of_mem _ v⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ e
    exact f.toOrderHom.monotone (a _ hx e)
  · rintro _ ⟨x,hx,rfl⟩ e
    exact f.toOrderHom.monotone (b _ hx e)

lemma active_lift (f : d ⟶ l) {s : Flag d m} {j : Index l}
    (h : Active p (imageFlag f s) j) :
    ∃ x, Active (f ≫ p) s x ∧ f.toOrderHom x = j := by
  classical
  obtain ⟨⟨i,x,hx,rfl⟩,a,b⟩ := h
  let S := {y ∈ s 0 | f.toOrderHom y = f.toOrderHom x}
  by_cases ne : S.Nonempty
  · obtain ⟨y,hy⟩ := ne
    have ns : S.toFinset.Nonempty := ⟨y,Set.mem_toFinset.mpr hy⟩
    rcases (show p.toOrderHom (f.toOrderHom x) = 0 ∨ p.toOrderHom (f.toOrderHom x) = 1 from
      by exact (show ∀ z : Fin 2, z = 0 ∨ z = 1 by decide) _) with lo|hi
    · let z := S.toFinset.max' ns
      have hz := Set.mem_toFinset.mp (Finset.max'_mem _ ns)
      refine ⟨z,⟨⟨0,hz.1⟩,?_,fun _ _ e => cross_le (p := f ≫ p) (by
        change p.toOrderHom (f.toOrderHom z) = 0; rw [show f.toOrderHom z = _ from hz.2,lo]) e⟩,hz.2⟩
      intro w hw e
      by_contra! u
      have eq := le_antisymm (a _ (Set.mem_image_of_mem _ hw) e)
        (hz.2 ▸ f.toOrderHom.monotone u.le)
      exact u.not_ge (Finset.le_max' S.toFinset w (Set.mem_toFinset.mpr ⟨hw,eq⟩))
    · let z := S.toFinset.min' ns
      have hz := Set.mem_toFinset.mp (Finset.min'_mem _ ns)
      refine ⟨z,⟨⟨0,hz.1⟩,fun _ _ e => cross_le (p := f ≫ p) e (by
        change p.toOrderHom (f.toOrderHom z) = 1; rw [show f.toOrderHom z = _ from hz.2,hi]),?_⟩,hz.2⟩
      intro w hw e
      by_contra! u
      have eq := le_antisymm ((f.toOrderHom.monotone u.le).trans_eq hz.2)
        (b _ (Set.mem_image_of_mem _ hw) e)
      exact u.not_ge (Finset.min'_le S.toFinset w (Set.mem_toFinset.mpr ⟨hw,eq⟩))
  · refine ⟨x,⟨⟨i,hx⟩,?_,?_⟩,rfl⟩
    · intro w hw e
      by_contra! u
      exact ne ⟨w,hw,le_antisymm (a _ (Set.mem_image_of_mem _ hw) e)
        (f.toOrderHom.monotone u.le)⟩
    · intro w hw e
      by_contra! u
      exact ne ⟨w,hw,le_antisymm (f.toOrderHom.monotone u.le)
        (b _ (Set.mem_image_of_mem _ hw) e)⟩


lemma active_before (h : Admissible a b s) (g : Admissible b c u)
    (w : ∀ j, r j = s j ∪ u j) (mi : p.toOrderHom b = 0) (x : Index l) :
    Active p r x ↔ Active p u x := by
  constructor
  · rintro ⟨⟨i,hi⟩,d,e⟩
    simp only [w,Set.mem_union] at hi d e
    refine ⟨⟨i,?_⟩,fun _ hv => d _ (Or.inr hv),fun _ hv => e _ (Or.inr hv)⟩
    rcases hi with h'|h'
    · rw [le_antisymm ((h.2 i).2.2 h').2 (d b (Or.inr (g.2 0).1) mi)]
      exact (g.2 i).1
    · exact h'
  · rintro ⟨⟨i,hi⟩,d,e⟩
    have bx := d b (g.2 0).1 mi
    simp only [Active,w,Set.mem_union]
    refine ⟨⟨i,Or.inr hi⟩,?_,?_⟩
    · rintro j (hj|hj) v
      · exact ((h.2 0).2.2 hj).2.trans bx
      · exact d _ hj v
    · rintro j (hj|hj) v
      · have z := p.toOrderHom.monotone ((h.2 0).2.2 hj).2
        rw [mi,v] at z
        exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) z)
      · exact e _ hj v

lemma active_after (h : Admissible a b s) (g : Admissible b c u)
    (w : ∀ j, r j = s j ∪ u j) (mi : p.toOrderHom b = 1) (x : Index l) :
    Active p r x ↔ Active p s x := by
  constructor
  · rintro ⟨⟨i,hi⟩,d,e⟩
    simp only [w,Set.mem_union] at hi d e
    refine ⟨⟨i,?_⟩,fun _ hv => d _ (Or.inl hv),fun _ hv => e _ (Or.inl hv)⟩
    rcases hi with h'|h'
    · exact h'
    · rw [le_antisymm (e b (Or.inr (g.2 0).1) mi) ((g.2 i).2.2 h').1]
      exact (h.2 i).2.1
  · rintro ⟨⟨i,hi⟩,d,e⟩
    have bx := e b (h.2 0).2.1 mi
    simp only [Active,w,Set.mem_union]
    refine ⟨⟨i,Or.inl hi⟩,?_,?_⟩
    · rintro j (hj|hj) v
      · exact d _ hj v
      · have z := p.toOrderHom.monotone ((g.2 0).2.2 hj).1
        rw [mi,v] at z
        exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) z)
    · rintro j (hj|hj) v
      · exact e _ hj v
      · exact bx.trans ((g.2 0).2.2 hj).1


def Record.support (z : Record i n k m) : Set (Fin 3 × Index n) :=
  {y | ∃ j, Active (z.t ≫ cut) z.s j ∧ (z.t.toOrderHom j,z.time.toOrderHom j) = y}

lemma Ident.support {x y : Record i n k m} (h : Ident i n k m x y) :
    x.support = y.support := by
  cases h with
  | reindex F t p f h lo hi x v =>
    ext z
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_,active_image (p := t ≫ cut) f hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨l,hl,rfl⟩ := active_lift f hj
      exact ⟨l,hl,rfl⟩
  | before F t p h g d e lo mi hi x v =>
    simp only [Record.support,active_before h g e mi]
  | after F t p h g d e lo mi hi x v =>
    simp only [Record.support,active_after h g e mi]

def support (z : ((resolution i n).obj k).obj (op m)) : Set (Fin 3 × Index n) :=
  Quot.lift Record.support (fun _ _ h => h.support) z

lemma support_restrict (z : ((resolution i n).obj k).obj (op m)) (f : d ⟶ m) :
    support (i := i) (n := n) (((resolution i n).obj k).map f.op z) ⊆ support z := by
  induction z using Quot.ind with
  | _ x =>
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,active_restrict x.h f hj,rfl⟩

lemma support_post (z : ((resolution i n).obj k).obj (op m)) (v : k ⟶ k') :
    support (i := i) (n := n) (((resolution i n).map v).app _ z) = support z := by
  induction z using Quot.ind with
  | _ x => rfl

def Known (s : Set (Fin 3 × Index n)) : Prop :=
  (∀ y ∈ s, y.1 ≠ 1) ∨ ∃ j, ∀ y ∈ s, y.2 ≠ j

lemma Known.mono {s t : Set (Fin 3 × Index n)} (e : Known t) (h : s ⊆ t) : Known s := by
  rcases e with v|⟨j,w⟩
  · exact Or.inl (fun y hy => v _ (h hy))
  · exact Or.inr ⟨j,fun y hy => w _ (h hy)⟩

def prescribed (i : A ⟶ B) (n : SimplexCategory) : Extension.Domain (resolution i n) where
  part k :=
    { obj m := {z | Known (support (i := i) (n := n) (k := op k) (m := m.unop) z)}
      map := by
        intro m l a x hx
        exact Known.mono hx (support_restrict x a.unop) }
  stable := by
    intro k l a m x hx
    change Known (support (i := i) (n := n) (((resolution i n).map a.op).app m x))
    rw [support_post]
    exact hx

open Extension Limits

lemma boxMono (i : A ⟶ B) (j : T ⟶ U) [Mono i] [Mono j] (k : SimplexCategoryᵒᵖ) :
    Mono ((boxMap i j).app k) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  let a := (horiz i T).app k |>.app m
  let b := (vert A j).app k |>.app m
  let r := (vert B j).app k |>.app m
  let s := (horiz i U).app k |>.app m
  have pull : IsPullback a b r s := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl,?_,?_⟩
    · rintro x y ⟨u,v⟩
      exact Prod.ext (congrArg (fun z : A.obj k × U.obj m => z.1) v) (congrArg (fun z : B.obj k × T.obj m => z.2) u)
    · intro x y h
      exact ⟨(y.1,x.2),Prod.ext (congrArg (fun z : B.obj k × U.obj m => z.1) h.symm) rfl,
        Prod.ext rfl (congrArg (fun z : B.obj k × U.obj m => z.2) h)⟩
  have : Mono r := by
    rw [CategoryTheory.mono_iff_injective]
    intro x y e
    exact Prod.ext (congrArg (fun z : B.obj k × U.obj m => z.1) e)
      ((CategoryTheory.mono_iff_injective (j.app m)).mp inferInstance (congrArg (fun z : B.obj k × U.obj m => z.2) e))
  have po := ((IsPushout.of_hasPushout (horiz i T) (vert A j)).app k).app m
  refine Types.mono_of_isPushout_of_isPullback po pull ?_ ?_ ?_
  · exact NatTrans.congr_app (NatTrans.congr_app (show pushout.inl _ _ ≫ boxMap i j =
      vert B j by rw [boxMap,pushout.inl_desc]) k) m
  · exact NatTrans.congr_app (NatTrans.congr_app (show pushout.inr _ _ ≫ boxMap i j =
      horiz i U by rw [boxMap,pushout.inr_desc]) k) m
  · intro x y _ _ e
    exact Prod.ext ((CategoryTheory.mono_iff_injective (i.app k)).mp inferInstance
      (congrArg (fun z : B.obj k × U.obj m => z.1) e)) (congrArg (fun z : B.obj k × U.obj m => z.2) e)

variable {N : ℕ}
lemma record_known (z : Record i ⦋N⦌ k m) (hz : Known z.support) :
    (∃ y, i.app k y = z.project.1) ∨ z.project.2 ∈ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).obj (op m) := by
  rcases hz with h|⟨j,h⟩
  · let w := (flagTime _ z.h z.lo).toOrderHom 0
    have hw := active_last z.h z.lo 0
    have hn : z.t.toOrderHom w ≠ 1 := h _ ⟨w,hw,rfl⟩
    have e : z.t.toOrderHom w = 0 :=
      (show ∀ v : Fin 3, v ≠ 1 → cut.toOrderHom v = 0 → v = 0 by decide) _ hn
        (time_spec _ z.h z.lo 0).1.2
    have ea : z.t.toOrderHom z.a = 0 := le_antisymm
      ((z.t.toOrderHom.monotone ((z.h.2 0).2.2 (time_spec _ z.h z.lo 0).1.1).1).trans_eq e)
      (Fin.zero_le _)
    obtain ⟨y,hy⟩ := z.x.property ea
    exact Or.inl ⟨A.map (z.F.map (homOfLE (leEnds z.h)) ≫ z.out) y,by
      rw [NatTrans.naturality_apply,hy]; rfl⟩
  · right
    intro hs
    obtain ⟨l,hl⟩ := hs j
    exact h _ ⟨_,active_last z.h z.lo l,rfl⟩ hl

def partialResolution (i : A ⟶ B) (n : SimplexCategory) : Diagrams.{u} where
  obj k := ((prescribed i n).part k.unop).toSSet
  map f :=
    { app _ := ↾fun x => ⟨_,(prescribed i n).stable f.unop x.property⟩
      naturality := by
        intro m l a
        ext x
        apply Subtype.ext
        exact NatTrans.naturality_apply ((resolution i n).map f) a x.val }
  map_id := by
    intro k
    ext m x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((resolution i n).map_id k) m) x.val
  map_comp := by
    intro k l d a b
    ext m x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((resolution i n).map_comp a b) m) x.val

def inclusion (i : A ⟶ B) (n : SimplexCategory) : partialResolution i n ⟶ resolution i n where
  app k := ((prescribed i n).part k.unop).ι
  naturality := by intros; rfl

lemma inBox (i : A ⟶ B) (N : ℕ) (k : SimplexCategoryᵒᵖ) :
    Subcomplex.range ((inclusion i ⦋N⦌ ≫ projection i ⦋N⦌).app k) ≤
      Subcomplex.range ((boxMap i ∂Δ[N].ι).app k) := by
  rintro m _ ⟨⟨x,hx⟩,rfl⟩
  induction x using Quot.ind with
  | _ z =>
    have e := record_known z hx
    rcases e with ⟨y,hy⟩|h
    · let a := pushout.inr (horiz i (∂Δ[N] : SSet)) (vert A ∂Δ[N].ι)
      have w : a ≫ boxMap i ∂Δ[N].ι = horiz i Δ[N] := by rw [boxMap,pushout.inr_desc]
      refine ⟨(a.app k).app m (y,z.project.2),?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app w k) m) _).trans ?_
      exact Prod.ext hy rfl
    · let a := pushout.inl (horiz i (∂Δ[N] : SSet)) (vert A ∂Δ[N].ι)
      have w : a ≫ boxMap i ∂Δ[N].ι = vert B ∂Δ[N].ι := by rw [boxMap,pushout.inl_desc]
      refine ⟨(a.app k).app m (z.project.1,⟨z.project.2,h⟩),?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app w k) m) _).trans ?_
      rfl


def partialMap (i : A ⟶ B) [Mono i] (N : ℕ) (k : SimplexCategoryᵒᵖ) :
    (partialResolution i ⦋N⦌).obj k ⟶ (prescribedBox i ∂Δ[N].ι).obj k :=
  have := boxMono i ∂Δ[N].ι k
  Subcomplex.lift _ (inBox i N k) ≫ inv (Subcomplex.toRange ((boxMap i ∂Δ[N].ι).app k))

lemma partialMap_fac (i : A ⟶ B) [Mono i] (N : ℕ) (k : SimplexCategoryᵒᵖ) :
    partialMap i N k ≫ (boxMap i ∂Δ[N].ι).app k =
      (inclusion i ⦋N⦌ ≫ projection i ⦋N⦌).app k := by
  have := boxMono i ∂Δ[N].ι k
  unfold partialMap
  rw [Category.assoc]
  have w := IsIso.inv_hom_id_assoc (Subcomplex.toRange ((boxMap i ∂Δ[N].ι).app k))
    (Subcomplex.range ((boxMap i ∂Δ[N].ι).app k)).ι
  rw [Subcomplex.toRange_ι] at w
  rw [w]
  rfl

def partialProjection (i : A ⟶ B) [Mono i] (N : ℕ) :
    partialResolution i ⦋N⦌ ⟶ prescribedBox i ∂Δ[N].ι where
  app := partialMap i N
  naturality := by
    intro k l a
    have := boxMono i ∂Δ[N].ι l
    apply (cancel_mono ((boxMap i ∂Δ[N].ι).app l)).mp
    rw [Category.assoc,partialMap_fac,Category.assoc,(boxMap _ _).naturality,← Category.assoc,
      partialMap_fac]
    exact (inclusion i ⦋N⦌ ≫ projection i ⦋N⦌).naturality a

lemma projection_square (i : A ⟶ B) [Mono i] (N : ℕ) :
    partialProjection i N ≫ boxMap i ∂Δ[N].ι = inclusion i ⦋N⦌ ≫ projection i ⦋N⦌ :=
  NatTrans.ext (funext (partialMap_fac i N))


def Record.cls (x : Record i n k m) : ((resolution i n).obj k).obj (op m) :=
  Quot.mk _ x

end Crossing

namespace Realize
open Crossing MonoidalCategory CartesianMonoidalCategory Strict
variable {i : A ⟶ B} {n m l d : SimplexCategory} {k k' : SimplexCategoryᵒᵖ}
    {F : Index l ⥤ SimplexCategoryᵒᵖ} {t : l ⟶ ⦋2⦌} {a b c : Index l}
    {s u r : Flag l m}

abbrev cap : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1
abbrev weights (i : A ⟶ B) := ComposableArrows.mk₁ (weightMap i)
abbrev base (i : A ⟶ B) (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌) :=
  (t ≫ cap).toOrderHom.toFunctor.prod' F ⋙ Functor.uncurry.obj (weights i)

def value (i : A ⟶ B) (e : Fin 2) (k : SimplexCategoryᵒᵖ) :
    ((weights i).obj e).obj k ⟶ disc (B.obj k) :=
  ((weights i).map (homOfLE (show e ≤ 1 from Fin.le_last _))).app k

lemma value_in (i : A ⟶ B) (e : Fin 3) (x : (((weights i).obj (cap.toOrderHom e)).obj k).obj (op m))
    (h : e = 0) : ∃ y, i.app k y = (value i _ k).app _ x := by
  subst e
  exact ⟨x,rfl⟩

def input (x : ((base i F t).obj a).obj (op m)) : Input i F t a :=
  ⟨(value i _ _).app _ x,value_in _ _ x⟩

lemma input_nat (x : ((base i F t).obj a).obj (op m)) (α : d ⟶ m) :
    input (i := i) (F := F) (t := t) (a := a) (((base i F t).obj a).map α.op x) =
      input (i := i) (F := F) (t := t) (a := a) x := by
  apply Subtype.ext
  exact NatTrans.naturality_apply (value i _ _) α.op x

variable {G : Diagrams.{u}} (q : resolution i n ⟶ G) (p : l ⟶ n)

def action (h : Admissible a b s) (lo : (t ≫ cut).toOrderHom a = 0)
    (hi : (t ≫ cut).toOrderHom b = 1) :
    Family m ((base i F t).obj a) (G.obj (F.obj b)) where
  app j := ↾fun x => (q.app (F.obj b)).app j
    ((Record.mk l F t p a b s h lo hi (input (i := i) (F := F) (t := t) (a := a) x.2)
      (𝟙 _)).restrict (stdSimplex.objEquiv x.1)).cls
  naturality := by
    intro j k α
    ext x
    let z (j : SimplexCategoryᵒᵖ) (y : ((base i F t).obj a).obj j) :=
      Record.mk l F t p a b s h lo hi (input (i := i) (F := F) (t := t) (a := a) y) (𝟙 _)
    change (q.app _).app k ((z k (((base i F t).obj a).map α x.2)).restrict
      (α.unop ≫ stdSimplex.objEquiv x.1)).cls = (G.obj _).map α ((q.app _).app j
        ((z j x.2).restrict (stdSimplex.objEquiv x.1)).cls)
    rw [← NatTrans.naturality_apply]
    unfold z
    erw [input_nat (i := i) (F := F) (t := t) (a := a) x.2 α.unop]
    rfl

section
variable (L R : Index l ⥤ SSet.{u}) (hl : ∀ j, (L.obj j).KanComplex)
    (hr : ∀ j, (R.obj j).KanComplex)

def place (j : Index l) : Fin 2 → Space.{u}
  | 0 => ⟨L.obj j,hl j⟩
  | 1 => ⟨R.obj j,hr j⟩

abbrev FamilyAt (a b : Index l) (e f : Fin 2) (m : SimplexCategory) :=
  e = 0 → f = 1 → Family m (L.obj a) (R.obj b)

def choose (v : a ⟶ b) (e f : Fin 2) (h : e ≤ f) (w : FamilyAt L R a b e f m) :
    Family m (place L R hl hr a e).val (place L R hl hr b f).val :=
  match e,f with
  | 0,0 => snd _ _ ≫ L.map v
  | 1,1 => snd _ _ ≫ R.map v
  | 0,1 => w rfl rfl
  | 1,0 => False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)

end

abbrev WeightKan (i : A ⟶ B) := ∀ j k, (((weights i).obj j).obj k).KanComplex
abbrev ObjectKan (G : Diagrams.{u}) := ∀ j, (G.obj j).KanComplex

def Supported (t : l ⟶ ⦋2⦌) : Prop :=
  (∀ j, t.toOrderHom j ≠ 1) ∨ ¬ Function.Surjective p.toOrderHom

lemma supported_record (z : Record i n k m) (h : Supported z.time z.t) :
    Known z.support := by
  rcases h with w|w
  · left
    rintro _ ⟨j,_,rfl⟩
    exact w j
  · obtain ⟨x,hx⟩ := not_forall.mp w
    right
    refine ⟨x,?_⟩
    rintro _ ⟨j,_,rfl⟩ e
    exact hx ⟨j,e⟩

end Realize

namespace Assembly
open Crossing Realize Extension MonoidalCategory Strict
variable {i : A ⟶ B} {n m l : SimplexCategory} {F : Index l ⥤ SimplexCategoryᵒᵖ}
  {t : l ⟶ ⦋2⦌} {a b : Index l} {s : Flag l m} {G : Diagrams.{u}} {p : l ⟶ n}

def generate (i : A ⟶ B) (F : Index l ⥤ SimplexCategoryᵒᵖ) (w : Supported p t)
    (h : Admissible a b s) (lo : (t ≫ cut).toOrderHom a = 0)
    (up : (t ≫ cut).toOrderHom b = 1) :
    Family m ((base i F t).obj a) ((partialResolution i n).obj (F.obj b)) where
  app j := ↾fun x =>
    let z := Record.mk l F t p a b s h lo up (input (i := i) (F := F) (t := t) (a := a) x.2) (𝟙 _)
    ⟨(z.restrict (stdSimplex.objEquiv x.1)).cls, supported_record (z.restrict _) w⟩
  naturality := by
    intro j k α
    ext x : 3
    apply Subtype.ext
    exact NatTrans.naturality_apply (action (F := F) (𝟙 (resolution i n)) p h lo up) α x

variable (f : partialResolution i n ⟶ G) (hi : WeightKan i) (hg : ObjectKan G)

def Describes (F : Index l ⥤ SimplexCategoryᵒᵖ) (w : Supported p t)
    (Z : CoherentSimplex KanComplex.{u} false l) : Prop :=
  Z.ob = (fun j => place (base i F t) (F ⋙ G) (fun _ => hi _ _) (fun _ => hg _) j
    ((t ≫ cut).toOrderHom j)) ∧
  HEq Z.act (fun a b m s (h : Admissible (m := m) a b s) =>
    choose (base i F t) (F ⋙ G) (fun _ => hi _ _) (fun _ => hg _)
      (homOfLE (leEnds h)) _ _ ((t ≫ cut).toOrderHom.monotone (leEnds h))
      (fun r v => generate i F w h r v ≫ f.app (F.obj b)))

attribute [local instance] uliftCategory
variable {N : ℕ}

lemma diagSupported (p : l ⟶ ⦋N⦌) (u : l ⟶ ⦋1⦌) :
    Supported p (u ≫ SimplexCategory.δ 1) :=
  Or.inl fun _ => (show ∀ j, (SimplexCategory.δ (1 : Fin 3)).toOrderHom j ≠ 1 by decide) _

def Encodes (i : A ⟶ B) (G : Diagrams.{u}) (hi : WeightKan i) (hg : ObjectKan G)
    (f : partialResolution i ⦋N⦌ ⟶ G)
    (r : Δ[N] ⟶ Mapping Δ[1] simplicialSpaces.{u})
    (v : (∂Δ[N] : SSet) ⟶ Mapping Δ[2] simplicialSpaces.{u}) : Prop :=
  (∀ j (x : (simplexIndex.{u}.op ⊗ (Δ[1] ⊗ Δ[N])).obj j),
    Describes f hi hg (indices x.1) (diagSupported (stdSimplex.objEquiv x.2.2)
      (stdSimplex.objEquiv x.2.1)) ((uncurry (uncurry r)).app j x)) ∧
  (∀ j (x : (simplexIndex.{u}.op ⊗ (Δ[2] ⊗ (∂Δ[N] : SSet))).obj j),
    Describes f hi hg (indices x.1) (t := stdSimplex.objEquiv x.2.1)
      (p := stdSimplex.objEquiv x.2.2.val) (Or.inr x.2.2.property)
      ((uncurry (uncurry v)).app j x))

abbrev shape (i : A ⟶ B) (hi : WeightKan i) : Relations.Arrow simplicialSpaces.{u} :=
  SSet.yonedaEquiv (curry (cylinder (weights i) hi))

def Encoding (i : A ⟶ B) (G : Diagrams.{u}) : Prop :=
  ∀ (hi : WeightKan i) (hg : ObjectKan G) (N : ℕ)
    (r : Δ[N] ⟶ mappingSpace (Triangle.start (shape i hi)) (Named (realize G hg)))
    (v : (∂Δ[N] : SSet) ⟶ Mapping Δ[2] simplicialSpaces.{u}),
    v ≫ edgeRestriction simplicialSpaces 2 = SSet.const (Triangle.edge (shape i hi)) →
    v ≫ edgeRestriction simplicialSpaces 1 = ∂Δ[N].ι ≫ r ≫ forgetEndpoints _ _ →
    ∃ f, Encodes i G hi hg f (r ≫ forgetEndpoints _ _) v

def Cylinders (i : A ⟶ B) [Mono i] : Prop :=
  ∀ N k, CylinderGood ((partialProjection i N).app k)

end Assembly

namespace Expected
open Assembly

def locality : Prop :=
  ∀ (s : Option ℕ → Relations.Arrow simplicialSpaces.{u}), IsTests s →
    ∀ (C : SSet.{u}) [C.Quasicategory] (y : Vertex simplicialSpaces.{u}),
      IsGamma C y → Relations.Local (Set.range s) y

def comparison : Prop :=
  (∀ (A B : SSet.{u}) (i : A ⟶ B) [Mono i] (C : SSet.{u}) [C.Quasicategory],
    Encoding i (gamma.obj C)) →
  (∀ (A B : SSet.{u}) (i : A ⟶ B) [Mono i], Cylinders i) →
  ∀ (s : Option ℕ → Relations.Arrow simplicialSpaces.{u}), IsTests s →
    ∀ (C : SSet.{u}) [C.Quasicategory] (y : Vertex simplicialSpaces.{u}),
      IsGamma C y → Relations.Local (Set.range s) y

end Expected
end GeoVolumeTwo.MotSegalLocality
