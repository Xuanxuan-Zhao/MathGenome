import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsRankSquare
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankSection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotRelationsRankUnion
open Mot SSet
variable {P : Type u} [PartialOrder P]

namespace Square
abbrev L (P : Type u) := P × Fin 2 × Fin 2
-- Use the category of the product order consistently with System.extendProjected.
local instance (priority := high) : SmallCategory (L P) := Preorder.smallCategory _
variable {m l : SimplexCategoryᵒᵖ}
abbrev c (k : Fin 2) (m : SimplexCategoryᵒᵖ) : I.{u}.obj m := stdSimplex.const 1 k m
abbrev first (t : I.{u}.obj m) := stdSimplex.asOrderHom t 0

def pack (x : (nerve P).obj m) (t j : I.{u}.obj m) : (nerve (L P)).obj m where
  obj i := (x.obj i, stdSimplex.asOrderHom t i, stdSimplex.asOrderHom j i)
  map e := homOfLE ⟨leOfHom (x.map e), (stdSimplex.asOrderHom t).monotone (leOfHom e),
    (stdSimplex.asOrderHom j).monotone (leOfHom e)⟩

def cube (P : Type u) [PartialOrder P] : (nerve P ⊗ I) ⊗ I ⟶ nerve (L P) where
  app _ := ↾fun z => pack z.1.1 z.1.2 z.2
  naturality := by intros; ext z i <;> rfl

def base (z : (nerve (L P)).obj m) : (nerve P).obj m where
  obj i := (z.obj i).1
  map e := homOfLE (leOfHom (z.map e)).1

def tCoord (z : (nerve (L P)).obj m) : I.{u}.obj m :=
  stdSimplex.objMk ⟨fun i => (z.obj i).2.1, fun _ _ h => (leOfHom (z.map (homOfLE h))).2.1⟩
def jCoord (z : (nerve (L P)).obj m) : I.{u}.obj m :=
  stdSimplex.objMk ⟨fun i => (z.obj i).2.2, fun _ _ h => (leOfHom (z.map (homOfLE h))).2.2⟩

/-- A chain lies on a side when one interval coordinate is constant. -/
def rim (P : Type u) [PartialOrder P] : (nerve (L P)).Subcomplex where
  obj m := {z | (∃ k, tCoord z = c k m) ∨ ∃ k, jCoord z = c k m}
  map {m l} φ := by
    intro z h
    rcases h with ⟨k,h⟩|⟨k,h⟩
    · exact Or.inl ⟨k,congrArg (I.map φ) h⟩
    · exact Or.inr ⟨k,congrArg (I.map φ) h⟩

variable {F : System P} (H V : Fin 2 → Side F)
-- Only boundary values will be used. The corner equations reconcile the two choices.
open Classical in
def value {s : P} (x : (U s).obj m) (t j : I.{u}.obj m) : (F.D s).obj m :=
  if t = c (first t) m then (H (first t) s).app m (x,j)
  else (V (first j) s).app m (x,t)

lemma horizontal {s : P} (x : (U s).obj m) (k : Fin 2) (j : I.{u}.obj m) :
    value H V x (c k m) j = (H k s).app m (x,j) := by
  unfold value
  split
  · rfl
  · rename_i h; exact (h rfl).elim

variable (corn : ∀ k b s, ep _ b ≫ H k s = ep _ k ≫ V b s)
include corn in
lemma vertical {s : P} (x : (U s).obj m) (t : I.{u}.obj m) (b : Fin 2) :
    value H V x t (c b m) = (V b s).app m (x,t) := by
  unfold value
  split
  · rename_i h
    exact (congrArg (fun f : U s ⟶ F.D s => f.app m x) (corn (first t) b s)).trans
      (congrArg (fun a : I.obj m => (V b s).app m (x,a)) h.symm)
  · rfl

/-- Use the endpoint of the corresponding V side at each product vertex. -/
def pulled : System (L P) where
  D i := F.D i.1
  res h := F.res h.1
  one _ := F.one _
  comp a b := F.comp a.1 b.1
  v i := (ep _ i.2.1 ≫ V i.2.2 i.1).app _ (origin i.1)

def data (z : (rim P).toSSet.obj m) (i : L P) (h : i ≤ z.val.obj 0) :
    (F.D i.1).obj m :=
  value H V (s := i.1) ⟨base z.val,h.1⟩ (tCoord z.val) (jCoord z.val)

include corn in
lemma natural (φ : m ⟶ l) (z : (rim P).toSSet.obj m) (i : L P) (h : i ≤ z.val.obj 0)
    (h' : i ≤ ((rim P).toSSet.map φ z).val.obj 0) :
    (F.D i.1).map φ (data H V z i h) = data H V ((rim P).toSSet.map φ z) i h' := by
  let x : (U i.1).obj m := ⟨base z.val,h.1⟩
  change (F.D i.1).map φ (value H V x (tCoord z.val) (jCoord z.val)) =
    value H V ((U i.1).map φ x) (I.map φ (tCoord z.val)) (I.map φ (jCoord z.val))
  rcases z.property with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,horizontal,show I.map φ (c.{u} k m) = c k l from rfl,horizontal]
    exact (congrArg (fun f : (U i.1 ⊗ I).obj m ⟶ (F.D i.1).obj l => f (x,jCoord z.val))
      ((H k i.1).naturality φ)).symm
  · rw [hk,vertical H V corn,show I.map φ (c.{u} k m) = c k l from rfl,vertical H V corn]
    exact (congrArg (fun f : (U i.1 ⊗ I).obj m ⟶ (F.D i.1).obj l => f (x,tCoord z.val))
      ((V k i.1).naturality φ)).symm

include corn in
lemma restrict (ch : ∀ k, Compatible F (H k)) (cv : ∀ k, Compatible F (V k))
    (z : (rim P).toSSet.obj m) {i r : L P} (h : i ≤ r) (g : r ≤ z.val.obj 0) :
    (F.res h.1).app _ (data H V z r g) = data H V z i (h.trans g) := by
  let x : (U r.1).obj m := ⟨base z.val,g.1⟩
  unfold data
  rcases z.property with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,horizontal,horizontal]
    exact congrArg (fun f : U r.1 ⊗ I ⟶ F.D i.1 => f.app m (x,jCoord z.val)) (ch k h.1).symm
  · rw [hk,vertical H V corn,vertical H V corn]
    exact congrArg (fun f : U r.1 ⊗ I ⟶ F.D i.1 => f.app m (x,tCoord z.val)) (cv k h.1).symm

include corn in
lemma atOrigin (z : Vertex (rim P).toSSet) :
    data H V z _ le_rfl = (pulled V).v (z.val.obj 0) := by
  have ej : jCoord z.val = c (z.val.obj 0).2.2 _ := by
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have et : tCoord z.val = c (z.val.obj 0).2.1 _ := by
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have ex : (⟨base z.val,le_rfl⟩ : Vertex (U (z.val.obj 0).1)) = origin _ := by
    apply Subtype.ext
    ext i
    fin_cases i
    rfl
  unfold data
  rw [ej,vertical H V corn,et,ex]
  rfl

/-- Outside the boundary the last coordinate must start at zero. -/
lemma missing {n : ℕ} (z : (nerve (L P)) _⦋n⦌) (h : z ∉ (rim P).obj _) :
    (z.obj 0).2.2 = 0 := by
  by_contra hn
  apply h
  right
  refine ⟨1,?_⟩
  apply stdSimplex.ext
  intro i
  have hi : (z.obj 0).2.2 ≤ (z.obj i).2.2 := (leOfHom (z.map (homOfLE (Fin.zero_le i)))).2.2
  change (z.obj i).2.2 = 1
  omega

lemma dataPack {s : P} (x : (U s).obj m) (t j : I.{u}.obj m)
    (h : pack x.val t j ∈ (rim P).obj m) :
    data H V ⟨pack x.val t j,h⟩ (s,0,0)
      ⟨x.property,Fin.zero_le _,Fin.zero_le _⟩ = value H V x t j := by
  have hx : (⟨base (pack x.val t j),x.property⟩ : (U s).obj m) = x := by
    apply Subtype.ext
    ext i
    rfl
  unfold data
  rw [hx]
  congr 1 <;> apply stdSimplex.objEquiv.injective <;> ext i <;> rfl

include corn in
lemma fill {E : SSet.{u}} (p : ∀ i, F.D i ⟶ E)
    (hp : ∀ {i j} (h : i ≤ j), F.res h ≫ p i = p j)
    (q : ∀ i, (F.D i).Quasicategory)
    (ch : ∀ k, Compatible F (H k)) (cv : ∀ k, Compatible F (V k))
    (init : ∀ s (k : Fin 2) y, Contractible (mappingSpace ((ep _ k ≫ V 0 s).app _ (origin s)) y)) :
    ∃ w : (nerve P ⊗ I) ⊗ I ⟶ E, ∀ s k,
      ((ep _ k ▷ I) ≫ (((upper s).ι ▷ I) ▷ I)) ≫ w = H k s ≫ p s ∧
      ep _ k ≫ (((upper s).ι ▷ I) ▷ I) ≫ w = V k s ≫ p s := by
  have hi : ∀ n (x : (nerve (L P)).nonDegenerate (n+1)), x.val ∉ (rim P).obj _ →
      ∀ y, Contractible (mappingSpace ((pulled V).v (x.val.obj 0)) y) := by
    intro n x h
    let i := x.val.obj 0
    change ∀ y, Contractible (mappingSpace ((ep _ i.2.1 ≫ V i.2.2 i.1).app _ (origin i.1)) y)
    rw [show i.2.2 = 0 from missing x.val h]
    exact init _ _
  obtain ⟨w,hw⟩ := (pulled V).extendProjected (rim P) (fun i => p i.1)
    (fun h => hp h.1) (fun i => q i.1) (data H V) (natural H V corn)
    (restrict H V corn ch cv) (atOrigin H V corn) hi
  have hw' {m} {s : P} (x : (U s).obj m) (t j : I.{u}.obj m)
      (h : pack x.val t j ∈ (rim P).obj m) :
      w.app m (pack x.val t j) = (p s).app m (value H V x t j) :=
    (hw ⟨_,h⟩ (s,0,0) ⟨x.property,Fin.zero_le _,Fin.zero_le _⟩).trans
      (congrArg ((p s).app m) (dataPack H V x t j h))
  refine ⟨cube P ≫ w,?_⟩
  intro s k
  constructor
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    exact (hw' z.1 (c k m) z.2 (Or.inl ⟨k,rfl⟩)).trans
      (congrArg ((p s).app m) (horizontal H V z.1 k z.2))
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    exact (hw' z.1 z.2 (c k m) (Or.inr ⟨k,rfl⟩)).trans
      (congrArg ((p s).app m) (vertical H V corn z.1 z.2 k))
end Square
open Square

/-- Fill a projected square of compatible families over upper subcomplexes. -/
theorem System.fillSquare (F : System P) {E : SSet.{u}}
    (p : ∀ i, F.D i ⟶ E)
    (hp : ∀ {i j} (h : i ≤ j), F.res h ≫ p i = p j)
    (q : ∀ i, (F.D i).Quasicategory)
    (A B C D : Side F)
    (ha : Compatible F A) (hb : Compatible F B) (hc : Compatible F C) (hd : Compatible F D)
    (ac : ∀ s, ep _ 0 ≫ A s = ep _ 0 ≫ C s)
    (ad : ∀ s, ep _ 1 ≫ A s = ep _ 0 ≫ D s)
    (bc : ∀ s, ep _ 0 ≫ B s = ep _ 1 ≫ C s)
    (bd : ∀ s, ep _ 1 ≫ B s = ep _ 1 ≫ D s)
    (init : ∀ s (k : Fin 2) y, Contractible (mappingSpace ((ep _ k ≫ C s).app _ (origin s)) y)) :
    ∃ w : (nerve P ⊗ I) ⊗ I ⟶ E, ∀ s,
      ((ep _ 0 ▷ I) ≫ (((upper s).ι ▷ I) ▷ I)) ≫ w = A s ≫ p s ∧
      ((ep _ 1 ▷ I) ≫ (((upper s).ι ▷ I) ▷ I)) ≫ w = B s ≫ p s ∧
      ep _ 0 ≫ (((upper s).ι ▷ I) ▷ I) ≫ w = C s ≫ p s ∧
      ep _ 1 ≫ (((upper s).ι ▷ I) ▷ I) ≫ w = D s ≫ p s := by
  let H : Fin 2 → Side F := fun k => if k = 0 then A else B
  let V : Fin 2 → Side F := fun k => if k = 0 then C else D
  have corn : ∀ k b s, ep _ b ≫ H k s = ep _ k ≫ V b s := by
    intro k b
    fin_cases k <;> fin_cases b
    · exact ac
    · exact ad
    · exact bc
    · exact bd
  have ch : ∀ k, Compatible F (H k) := by
    intro k
    fin_cases k
    · exact ha
    · exact hb
  have cv : ∀ k, Compatible F (V k) := by
    intro k
    fin_cases k
    · exact hc
    · exact hd
  obtain ⟨w,h⟩ := Square.fill H V corn p hp q ch cv init
  exact ⟨w,fun s => ⟨(h s 0).1,(h s 1).1,(h s 0).2,(h s 1).2⟩⟩

end GeoVolumeTwo.MotRelationsRankUnion
