import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalEncoding
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalResolution

open CategoryTheory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalLocality
open Mot MotCategoriesComparison Strict Crossing Realize Assembly
namespace Encode
variable {A B : SSet.{u}} {i : A ⟶ B} {n m l d : SimplexCategory}
  {k k' : SimplexCategoryᵒᵖ} {G : Diagrams.{u}}
open MotMappingCore.LongHom

/-- To prove an invariant of records, it suffices to check records whose labels all occur
in the active support. First use the two strict compositions to remove the ends,
then retract the indexing chain onto the vertices that occur in the remaining flag. -/
theorem onActive (P : Record i n k m → Prop)
    (step : ∀ {z y}, Ident i n k m z y → (P z ↔ P y))
    (full : ∀ z, (∀ j, (z.t.toOrderHom j,z.time.toOrderHom j) ∈ z.support) → P z)
    (z : Record i n k m) : P z := by
  classical
  suffices small : ∀ y : Record i n k m, (∀ j, (∃ t, j ∈ y.s t) →
      (y.t.toOrderHom j,y.time.toOrderHom j) ∈ y.support) → P y by
    let a := (flagTime _ z.h z.lo).toOrderHom 0
    have ha := time_spec _ z.h z.lo 0
    let S := {j ∈ z.s 0 | (z.t ≫ cut).toOrderHom j = 1}
    have ne : S.toFinset.Nonempty := ⟨z.b,Set.mem_toFinset.mpr ⟨(z.h.2 0).2.1,z.hi⟩⟩
    let b := S.toFinset.min' ne
    have hb : b ∈ S := Set.mem_toFinset.mp (Finset.min'_mem _ ne)
    have ab : a ≤ b := cross_le ha.1.2 hb.2
    have la : z.a ≤ a := ((z.h.2 0).2.2 ha.1.1).1
    have br : b ≤ z.b := ((z.h.2 0).2.2 hb.1).2
    have am (j) : a ∈ z.s j := z.h.1 (Fin.zero_le _) ha.1.1
    have bm (j) : b ∈ z.s j := z.h.1 (Fin.zero_le _) hb.1
    have left := part_ok z.h.1 (fun j => (z.h.2 j).1) am la
    have rest := part_ok z.h.1 am (fun j => (z.h.2 j).2.1) (ab.trans br)
    have mid := part_ok z.h.1 am bm ab
    have right := part_ok z.h.1 bm (fun j => (z.h.2 j).2.1) br
    have w (j) : z.s j = part z.s z.a a j ∪ part z.s a z.b j := by
      rw [← part_join z.s la (ab.trans br)]
      exact (Set.inter_eq_self_of_subset_left (z.h.2 j).2.2).symm
    have e := Ident.before z.F z.t z.time left rest z.h w z.lo ha.1.2 z.hi z.x z.out
    have g := Ident.after z.F z.t z.time mid right rest (part_join z.s ab br)
      ha.1.2 hb.2 z.hi (carry la z.x) z.out
    apply (step e).mpr
    apply (step g).mpr
    apply small
    rintro j ⟨t,hj⟩
    rw [← g.support,← e.support]
    have r : j ∈ part z.s a b t := hj
    refine ⟨j,⟨⟨_,r.1⟩,fun x hx he => (ha.2 ⟨hx,he⟩).trans r.2.1,?_⟩,rfl⟩
    intro x hx he
    exact r.2.2.trans (Finset.min'_le S.toFinset x (Set.mem_toFinset.mpr ⟨hx,he⟩))
  intro y hy
  obtain ⟨f,e,w⟩ := retractFlag y.h
  have ha := e 0 _ (y.h.2 0).1
  have hb := e 0 _ (y.h.2 0).2.1
  have lo : (y.t ≫ cut).toOrderHom (f.toOrderHom y.a) = 0 := by rw [ha,y.lo]
  have hi : (y.t ≫ cut).toOrderHom (f.toOrderHom y.b) = 1 := by rw [hb,y.hi]
  have aux (a b : Index y.l) (s : Flag y.l m) (ea : a = y.a) (eb : b = y.b)
      (es : s = y.s) (h : Admissible a b s) (u : (y.t ≫ cut).toOrderHom a = 0)
      (v : (y.t ≫ cut).toOrderHom b = 1) :
      ∃ (x : Input i y.F y.t a) (o : y.F.obj b ⟶ k),
        Record.mk y.l y.F y.t y.time a b s h u v x o = y := by
    subst a b s
    exact ⟨y.x,y.out,rfl⟩
  obtain ⟨x,o,r⟩ := aux _ _ _ ha hb (fix_image e) (admissible_image f y.h) lo hi
  have g := Ident.reindex y.F y.t y.time f y.h lo hi x o
  rw [← r]
  apply (step g).mp
  apply full
  intro j
  rw [g.support,r]
  exact hy _ (w j)

/-- A relabeling into either the diagonal or a parameter face. It preserves the
lower and upper sides of every crossing. -/
structure Face (n : SimplexCategory) where
  c : ⦋2⦌ ⟶ ⦋2⦌
  p : n ⟶ n
  cut_eq : ∀ a, cut.toOrderHom (c.toOrderHom a) = cut.toOrderHom a
  zero : c.toOrderHom 0 = 0
  valid : (∀ a, c.toOrderHom a ≠ 1) ∨ ¬ Function.Surjective p.toOrderHom

namespace Face
variable (f : Face n)
def Fix (S : Set (Fin 3 × Index n)) := ∀ y ∈ S, f.c.toOrderHom y.1 = y.1 ∧ f.p.toOrderHom y.2 = y.2

lemma exists_fix {S : Set (Fin 3 × Index n)} (h : Known S) : ∃ f : Face n, f.Fix S := by
  classical
  rcases h with h|⟨j,h⟩
  · refine ⟨⟨cut ≫ SimplexCategory.δ 1,𝟙 _,by decide,by decide,Or.inl (by decide)⟩,?_⟩
    exact fun y hy => ⟨(show ∀ a : Fin 3, a ≠ 1 →
      (cut ≫ SimplexCategory.δ 1).toOrderHom a = a by decide) _ (h _ hy),rfl⟩
  by_cases e : S.Nonempty
  · obtain ⟨y,hy⟩ := e
    have ex (N : ℕ) (j y : Fin (N+1)) (hne : y ≠ j) :
        ∃ g : Fin (N+1) →o Fin (N+1), ¬ Function.Surjective g ∧ ∀ x, x ≠ j → g x = x := by
      let g (x : Fin (N+1)) := if x = j then
        (if _ : y < j then ⟨j.val-1,by omega⟩ else ⟨j.val+1,by omega⟩ : Fin (N+1)) else x
      have mono : Monotone g := by
        intro a b w
        unfold g
        apply Fin.le_def.mpr; split_ifs <;> (try dsimp only) <;> omega
      refine ⟨⟨g,mono⟩,?_,fun x hx => ite_eq_right hx⟩
      intro hs
      obtain ⟨x,hx⟩ := hs j
      change g x = j at hx
      unfold g at hx
      have ev := congrArg Fin.val hx; split_ifs at ev <;> (try dsimp only at ev) <;> omega
    obtain ⟨g,ng,hg⟩ := ex n.len j y.2 (h y hy)
    exact ⟨⟨𝟙 _,SimplexCategory.Hom.mk g,fun _ => rfl,rfl,Or.inr ng⟩,
      fun x hx => ⟨rfl,hg _ (h x hx)⟩⟩
  · exact ⟨⟨cut ≫ SimplexCategory.δ 1,𝟙 _,by decide,by decide,Or.inl (by decide)⟩,fun y hy => (e ⟨y,hy⟩).elim⟩


lemma low (t : l ⟶ ⦋2⦌) (a : Index l) :
    ((t ≫ f.c) ≫ cut).toOrderHom a = (t ≫ cut).toOrderHom a := f.cut_eq _

/-- Relabel a record while fixing its support. If the new input needs a lift to A,
the last lower vertex of the smallest flag forces the old input to have one too. -/
def move (z : Record i n k m) (h : f.Fix z.support) : Record i n k m :=
  ⟨z.l,z.F,z.t ≫ f.c,z.time ≫ f.p,z.a,z.b,z.s,z.h,(f.low _ _).trans z.lo,
    (f.low _ _).trans z.hi,⟨z.x.val,fun e => z.x.property (by
      let j := (flagTime _ z.h z.lo).toOrderHom 0
      have hj := time_spec _ z.h z.lo 0
      have le := z.t.toOrderHom.monotone ((z.h.2 0).2.2 hj.1.1).1
      have fix : f.c.toOrderHom (z.t.toOrderHom j) = z.t.toOrderHom j :=
        (h _ ⟨j,active_last z.h z.lo 0,rfl⟩).1
      have small : z.t.toOrderHom j ≤ 1 :=
        (show ∀ a : Fin 3, cut.toOrderHom a = 0 → a ≤ 1 by decide) _ hj.1.2
      change f.c.toOrderHom (z.t.toOrderHom z.a) = 0 at e
      by_contra bad
      have eq : z.t.toOrderHom z.a = z.t.toOrderHom j :=
        (show ∀ a b : Fin 3, a ≤ b → b ≤ 1 → a ≠ 0 → a = b by decide) _ _ le small bad
      rw [← eq] at fix
      exact bad (fix.symm.trans e))⟩,z.out⟩

lemma whole (z : Record i n k m) (h : f.Fix z.support) :
    Supported (f.move z h).time (f.move z h).t := by
  rcases f.valid with a|a
  · exact Or.inl fun _ => a _
  · exact Or.inr fun hs => a (fun j => by obtain ⟨x,hx⟩ := hs j; exact ⟨_,hx⟩)

lemma relates {z y : Record i n k m} (e : Ident i n k m z y)
    (hz : f.Fix z.support) (hy : f.Fix y.support) :
    Ident i n k m (f.move z hz) (f.move y hy) := by
  cases e with
  | reindex F t p g h lo hi x v =>
    exact .reindex F (t ≫ f.c) (p ≫ f.p) g h ((f.low _ _).trans lo)
      ((f.low _ _).trans hi) (f.move _ hy).x v
  | before F t p h g d w lo mi hi x v =>
    exact .before F (t ≫ f.c) (p ≫ f.p) h g d w ((f.low _ _).trans lo)
      ((f.low _ _).trans mi) ((f.low _ _).trans hi) (f.move _ hz).x v
  | after F t p h g d w lo mi hi x v =>
    exact .after F (t ≫ f.c) (p ≫ f.p) h g d w ((f.low _ _).trans lo)
      ((f.low _ _).trans mi) ((f.low _ _).trans hi) (f.move _ hz).x v

lemma unchanged (z : Record i n k m) (h : f.Fix z.support)
    (a : ∀ j, f.c.toOrderHom (z.t.toOrderHom j) = z.t.toOrderHom j)
    (b : ∀ j, f.p.toOrderHom (z.time.toOrderHom j) = z.time.toOrderHom j) :
    f.move z h = z := by
  have et : z.t ≫ f.c = z.t := by ext j : 3; exact a j
  have ep : z.time ≫ f.p = z.time := by ext j : 3; exact b j
  have aux (t : z.l ⟶ ⦋2⦌) (p : z.l ⟶ n) (e : t = z.t) (r : p = z.time)
      (lo : (t ≫ cut).toOrderHom z.a = 0) (hi : (t ≫ cut).toOrderHom z.b = 1)
      (x : Input i z.F t z.a) (hx : x.val = z.x.val) :
      Record.mk z.l z.F t p z.a z.b z.s z.h lo hi x z.out = z := by
    subst t p
    rw [show x = z.x from Subtype.ext hx]
  exact aux _ _ et ep _ _ (f.move z h).x rfl
end Face

/-- Compatible evaluations on records whose entire indexing chain is prescribed. -/
structure Raw (i : A ⟶ B) (n : SimplexCategory) (G : Diagrams.{u}) where
  val : ∀ {k m} (z : Record i n k m), Supported z.time z.t → (G.obj k).obj (op m)
  respect : ∀ {k m} {z w : Record i n k m}, Ident i n k m z w →
    ∀ hz hw, val z hz = val w hw
  restrict : ∀ {k m d} (z : Record i n k m) (α : d ⟶ m) (hz),
    val (z.restrict α) hz = (G.obj k).map α.op (val z hz)
  post : ∀ {k k' m} (z : Record i n k m) (v : k ⟶ k') (hz),
    val (z.post v) hz = (G.map v).app _ (val z hz)

namespace Raw
variable (R : Raw i n G)
def atFace (z : Record i n k m) (f : Face n) (h : f.Fix z.support) :=
  R.val (f.move z h) (f.whole z h)

lemma invariant {z y : Record i n k m} (e : Ident i n k m z y)
    (f : Face n) (h : f.Fix z.support) (g : f.Fix y.support) :
    R.atFace z f h = R.atFace y f g := R.respect (f.relates e h g) _ _

/-- Two relabelings fixing the active support give the same evaluation. Both
respect the generating relations, and on a reduced record each acts as the identity. -/
lemma independent (z : Record i n k m) (f g : Face n) :
    ∀ h w, R.atFace z f h = R.atFace z g w := by
  apply onActive (fun y => ∀ h w, R.atFace y f h = R.atFace y g w) _ _ z
  · intro x y e
    constructor
    · intro a h w
      rw [← R.invariant e f (e.support.symm ▸ h) h,← R.invariant e g (e.support.symm ▸ w) w]
      apply a
    · intro a h w
      rw [R.invariant e f h (e.support ▸ h),R.invariant e g w (e.support ▸ w)]
      apply a
  · intro y a h w
    unfold atFace
    have ef := f.unchanged y h (fun j => (h _ (a j)).1) (fun j => (h _ (a j)).2)
    have eg := g.unchanged y w (fun j => (w _ (a j)).1) (fun j => (w _ (a j)).2)
    congr 1
    exact ef.trans eg.symm


def eval (z : Record i n k m) (hz : Known z.support) :=
  R.atFace z (Face.exists_fix hz).choose (Face.exists_fix hz).choose_spec

lemma eval_eq (z : Record i n k m) (hz : Known z.support) (f : Face n) (h : f.Fix z.support) :
    R.eval z hz = R.atFace z f h := R.independent _ _ _ _ _

def evaluation : Descent.Evaluation i n G where
  val := R.eval
  respect := by
    intro k m z y e hz hy
    obtain ⟨f,h⟩ := Face.exists_fix hz
    rw [R.eval_eq _ hz f h,R.eval_eq _ hy f (e.support ▸ h)]
    exact R.invariant e f _ _
  restrict := by
    intro k m d z α hz hw
    obtain ⟨f,h⟩ := Face.exists_fix hz
    have a : f.Fix (z.restrict α).support := fun y hy =>
      h y (support_restrict (i := i) (n := n) (k := k) (m := m) z.cls α hy)
    rw [R.eval_eq _ hz f h,R.eval_eq _ hw f a]
    exact R.restrict (f.move z h) α (f.whole z h)
  post := by
    intro k k' m z v hz hw
    obtain ⟨f,h⟩ := Face.exists_fix hz
    rw [R.eval_eq _ hz f h,R.eval_eq _ hw f h]
    exact R.post (f.move z h) v (f.whole z h)

/-- The descended map recovers the original evaluation on every supported chain. -/
lemma desc (z : Record i n k m) (w : Supported z.time z.t) :
    (R.evaluation.descend.app k).app (op m) ⟨z.cls,supported_record z w⟩ = R.val z w := by
  rw [Descent.Evaluation.descend_mk]
  change R.eval z (supported_record z w) = _
  suffices ex : ∃ f : Face n, (∀ j, f.c.toOrderHom (z.t.toOrderHom j) = z.t.toOrderHom j) ∧
      (∀ j, f.p.toOrderHom (z.time.toOrderHom j) = z.time.toOrderHom j) by
    obtain ⟨f,a,b⟩ := ex
    have h : f.Fix z.support := by
      rintro _ ⟨j,_,rfl⟩
      exact ⟨a j,b j⟩
    rw [R.eval_eq _ _ f h]
    unfold atFace
    congr 1
    exact f.unchanged z h a b
  let S : Set (Fin 3 × Index n) := Set.range fun j => (z.t.toOrderHom j,z.time.toOrderHom j)
  have e : Known S := by
    rcases w with a|a
    · left
      rintro _ ⟨j,rfl⟩
      exact a j
    · obtain ⟨x,hx⟩ := not_forall.mp a
      right
      refine ⟨x,?_⟩
      rintro _ ⟨j,rfl⟩ eq
      exact hx ⟨j,eq⟩
  obtain ⟨f,h⟩ := Face.exists_fix e
  exact ⟨f,fun j => (h _ ⟨j,rfl⟩).1,fun j => (h _ ⟨j,rfl⟩).2⟩
end Raw

attribute [local instance] uliftCategory

def reverseChain (F : Index l ⥤ SimplexCategoryᵒᵖ) : Index l ⥤ SimplexCategory where
  obj i := (F.obj i.rev).unop
  map {i j} f := (F.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f)))).unop
  map_id i := by
    change (F.map (𝟙 i.rev)).unop = _
    rw [F.map_id]; rfl
  map_comp {i j k} f g := by
    let a := homOfLE (Fin.rev_le_rev.mpr (leOfHom f))
    let b := homOfLE (Fin.rev_le_rev.mpr (leOfHom g))
    change (F.map (b ≫ a)).unop = _
    rw [F.map_comp]; rfl

/-- Write a chain as a simplex of the opposite nerve, reversing the order of vertices. -/
def code (F : Index l ⥤ SimplexCategoryᵒᵖ) : simplexIndex.{u}.op.obj (op l) :=
  opObjEquiv.symm (reverseChain F ⋙ CategoryTheory.ULift.upFunctor)

lemma decode (F : Index l ⥤ SimplexCategoryᵒᵖ) : indices (code.{u} F) = F := by
  refine CategoryTheory.Functor.ext (fun j => congrArg F.obj (Fin.rev_rev j)) ?_
  intro a b h
  have aux (r s : Index l) (hr : r = a) (hs : s = b) (v : r ⟶ s) :
      F.map v = eqToHom (congrArg F.obj hr) ≫ F.map h ≫ eqToHom (congrArg F.obj hs.symm) := by
    subst r s
    rw [Subsingleton.elim v h]
    simp
  exact aux _ _ (Fin.rev_rev a) (Fin.rev_rev b) _

lemma encode (x : simplexIndex.{u}.op.obj (op l)) : code (indices x) = x := by
  apply opObjEquiv.injective
  let F : Index l ⥤ ULift.{u+1} SimplexCategory := opObjEquiv x
  change reverseChain (indices x) ⋙ CategoryTheory.ULift.upFunctor = F
  refine CategoryTheory.Functor.ext (fun j => congrArg F.obj (Fin.rev_rev j)) ?_
  intro a b h
  have aux (r s : Index l) (hr : r = a) (hs : s = b) (v : r ⟶ s) :
      F.map v = eqToHom (congrArg F.obj hr) ≫ F.map h ≫ eqToHom (congrArg F.obj hs.symm) := by
    subst r s
    rw [Subsingleton.elim v h]
    simp
  exact aux _ _ (Fin.rev_rev a) (Fin.rev_rev b) _

lemma code_nat (F : Index l ⥤ SimplexCategoryᵒᵖ) (α : d ⟶ l) :
    simplexIndex.op.map α.op (code.{u} F) = code (α.toOrderHom.toFunctor ⋙ F) := by
  rw [← encode (simplexIndex.op.map _ _),indices_nat,decode]

open MonoidalCategory CartesianMonoidalCategory
abbrev CS (l : SimplexCategory) := CoherentSimplex KanComplex.{u} false l

/-- Coherent simplices on the prescribed chains, with strict actions on either side. -/
structure Panel (i : A ⟶ B) (n : SimplexCategory) (G : Diagrams.{u})
    (hi : WeightKan i) (hg : ObjectKan G) where
  get : ∀ {l} (_F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌) (p : l ⟶ n),
    Supported p t → CS.{u} l
  nat : ∀ {l d} (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌) (p : l ⟶ n)
    (w : Supported p t) (α : d ⟶ l) (v : Supported (α ≫ p) (α ≫ t)),
    CoherentSimplex.restrict α (get F t p w) =
      get (α.toOrderHom.toFunctor ⋙ F) (α ≫ t) (α ≫ p) v
  left : ∀ {l} (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌) (p : l ⟶ n)
    (w : Supported p t), (∀ j, (t ≫ cut).toOrderHom j = 0) →
    get F t p w = fromDiagram (base i F t) (fun _ => hi _ _)
  right : ∀ {l} (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌) (p : l ⟶ n)
    (w : Supported p t), (∀ j, (t ≫ cut).toOrderHom j = 1) →
    get F t p w = fromDiagram (F ⋙ G) (fun _ => hg _)

variable {hi : WeightKan i} {hg : ObjectKan G}
  {F : Index l ⥤ SimplexCategoryᵒᵖ} {t : l ⟶ ⦋2⦌} {p : l ⟶ n}
  {a b c : Index l} {s u r : Flag l m}

lemma supported_pre (w : Supported p t) (α : d ⟶ l) : Supported (α ≫ p) (α ≫ t) := by
  rcases w with h|h
  · exact Or.inl fun _ => h _
  · exact Or.inr fun e => h (fun j => by obtain ⟨x,hx⟩ := e j; exact ⟨_,hx⟩)

/-- A flag action only depends on the restriction to a chain containing its vertices. -/
lemma sameAct (X Y : CS.{u} l) (h : Admissible a b s)
    (e : ∃ f : l ⟶ l, Fixes f s ∧ CoherentSimplex.restrict f X = CoherentSimplex.restrict f Y) :
    HEq (X.act a b m s h) (Y.act a b m s h) := by
  obtain ⟨f,hf,ef⟩ := e
  have aux (Z : CS.{u} l) :
      HEq ((CoherentSimplex.restrict f Z).act a b m s h) (Z.act a b m s h) := by
    dsimp only [CoherentSimplex.restrict]
    have g (a' b' : Index l) (s' : Flag l m) (ea : a' = a) (eb : b' = b) (es : s' = s)
        (h' : Admissible a' b' s') : HEq (Z.act a' b' m s' h') (Z.act a b m s h) := by
      subst a' b' s'; rfl
    exact g _ _ _ (hf 0 _ (h.2 0).1) (hf 0 _ (h.2 0).2.1) (fix_image hf) _
  exact (aux X).symm.trans (by rw [ef]; exact aux Y)

namespace Panel
variable (D : Panel i n G hi hg)
lemma lowAct (w : Supported p t) (h : Admissible a b s) (e : (t ≫ cut).toOrderHom b = 0) :
    HEq ((D.get F t p w).act a b m s h)
      (snd _ _ ≫ (base i F t).map (homOfLE (leEnds h)) :
        Family m ((base i F t).obj a) ((base i F t).obj b)) := by
  apply sameAct _ (fromDiagram (base i F t) (fun _ => hi _ _)) h
  obtain ⟨f,hf,g⟩ := retractFlag h
  refine ⟨f,hf,?_⟩
  rw [D.nat _ _ _ _ f (supported_pre w f),D.left]
  · rfl
  intro j
  obtain ⟨q,hq⟩ := g j
  exact le_antisymm (((t ≫ cut).toOrderHom.monotone ((h.2 q).2.2 hq).2).trans_eq e) (Fin.zero_le _)

lemma highAct (w : Supported p t) (h : Admissible a b s) (e : (t ≫ cut).toOrderHom a = 1) :
    HEq ((D.get F t p w).act a b m s h)
      (snd _ _ ≫ G.map (F.map (homOfLE (leEnds h))) :
        Family m (G.obj (F.obj a)) (G.obj (F.obj b))) := by
  apply sameAct _ (fromDiagram (F ⋙ G) (fun _ => hg _)) h
  obtain ⟨f,hf,g⟩ := retractFlag h
  refine ⟨f,hf,?_⟩
  rw [D.nat _ _ _ _ f (supported_pre w f),D.right]
  · rfl
  intro j
  obtain ⟨q,hq⟩ := g j
  exact le_antisymm (Fin.le_last _) (e ▸ (t ≫ cut).toOrderHom.monotone ((h.2 q).2.2 hq).1)

lemma obLow (w : Supported p t) (e : (t ≫ cut).toOrderHom a = 0) :
    ((D.get F t p w).ob a).val = (base i F t).obj a := by
  let f := l.const l a
  have eq := (D.nat F t p w f (supported_pre w f)).trans (D.left _ _ _ _ (fun _ => e))
  exact congrArg (fun Z : CS l => (Z.ob a).val) eq

lemma obHigh (w : Supported p t) (e : (t ≫ cut).toOrderHom a = 1) :
    ((D.get F t p w).ob a).val = G.obj (F.obj a) := by
  let f := l.const l a
  have eq := (D.nat F t p w f (supported_pre w f)).trans (D.right _ _ _ _ (fun _ => e))
  exact congrArg (fun Z : CS l => (Z.ob a).val) eq


end Panel

section
variable {X Y Z X' Y' Z' : SSet.{u}}

def adapt (e : X = X') (g : Y = Y') (f : Family m X Y) : Family m X' Y' := by
  subst X' Y'; exact f

lemma adapt_heq (e : X = X') (g : Y = Y') (f : Family m X Y) : HEq f (adapt e g f) := by
  subst X' Y'; rfl

lemma adapt_comp (e : X = X') (g : Y = Y') (j : Z = Z')
    (f : Family m X Y) (q : Family m Y Z) (v : Family m X Z)
    (h : ∀ x, run v x = run q (run f x)) (x : X'.obj (op m)) :
    run (adapt e j v) x = run (adapt g j q) (run (adapt e g f) x) := by
  subst X' Y' Z'; exact h x

lemma adapt_nat (e : X = X') (g : Y = Y') (f : Family m X Y) (α : d ⟶ m) :
    adapt e g ((stdSimplex.map α ▷ X) ≫ f) = (stdSimplex.map α ▷ X') ≫ adapt e g f := by
  subst X' Y'; rfl

lemma adapt_strict (e : X = X') (g : Y = Y') (f : Family m X Y) (v : Family m X' Y')
    (h : HEq f v) : adapt e g f = v := eq_of_heq ((adapt_heq e g f).symm.trans h)

end

namespace Panel
variable (D : Panel i n G hi hg)
def cross (F : Index l ⥤ SimplexCategoryᵒᵖ) (w : Supported p t) (h : Admissible a b s)
    (lo : (t ≫ cut).toOrderHom a = 0) (up : (t ≫ cut).toOrderHom b = 1) :=
  adapt (D.obLow (F := F) w lo) (D.obHigh w up) ((D.get F t p w).act a b m s h)

lemma before (w : Supported p t) (h : Admissible a b s) (g : Admissible b c u)
    (d : Admissible a c r) (e : ∀ j, r j = s j ∪ u j)
    (lo : (t ≫ cut).toOrderHom a = 0) (mi : (t ≫ cut).toOrderHom b = 0)
    (up : (t ≫ cut).toOrderHom c = 1) (x : ((base i F t).obj a).obj (op m)) :
    run (D.cross F w d lo up) x =
    run (D.cross F w g mi up) (((base i F t).map (homOfLE (leEnds h))).app _ x) := by
  have eq := adapt_comp (D.obLow (F := F) w lo) (D.obLow w mi) (D.obHigh w up) _ _ _
    ((D.get F t p w).comp _ _ _ _ _ _ _ h g d e) x
  rw [adapt_strict _ _ _ _ (D.lowAct (F := F) w h mi)] at eq
  exact eq

lemma after (w : Supported p t) (h : Admissible a b s) (g : Admissible b c u)
    (d : Admissible a c r) (e : ∀ j, r j = s j ∪ u j)
    (lo : (t ≫ cut).toOrderHom a = 0) (mi : (t ≫ cut).toOrderHom b = 1)
    (up : (t ≫ cut).toOrderHom c = 1) (x : ((base i F t).obj a).obj (op m)) :
    run (D.cross F w d lo up) x =
    (G.map (F.map (homOfLE (leEnds g)))).app _ (run (D.cross F w h lo mi) x) := by
  have eq := adapt_comp (D.obLow (F := F) w lo) (D.obHigh w mi) (D.obHigh w up) _ _ _
    ((D.get F t p w).comp _ _ _ _ _ _ _ h g d e) x
  rw [adapt_strict _ _ _ _ (D.highAct (F := F) w g mi)] at eq
  exact eq

lemma restrictCross (w : Supported p t) (h : Admissible a b s)
    (lo : (t ≫ cut).toOrderHom a = 0) (up : (t ≫ cut).toOrderHom b = 1)
    (α : d ⟶ m) (g : Admissible a b (s ∘ α.toOrderHom)) :
    D.cross F w g lo up = (stdSimplex.map α ▷ _) ≫ D.cross F w h lo up := by
  unfold cross
  rw [(D.get F t p w).natural _ _ _ _ h _ α g,adapt_nat]

lemma reindex (w : Supported p t) (α : d ⟶ l) {a b : Index d} {s : Flag d m}
    (h : Admissible a b s) (lo : (t ≫ cut).toOrderHom (α.toOrderHom a) = 0)
    (up : (t ≫ cut).toOrderHom (α.toOrderHom b) = 1) :
    D.cross (α.toOrderHom.toFunctor ⋙ F) (supported_pre w α) h lo up =
      D.cross F w (admissible_image α h) lo up := by
  unfold cross
  apply adapt_strict
  refine HEq.trans ?_ (adapt_heq _ _ _)
  have aux (X Y : CS.{u} d) (e : X = Y) : HEq (X.act a b m s h) (Y.act a b m s h) := by
    subst Y; rfl
  exact aux _ _ (D.nat F t p w α _).symm

end Panel

section
variable [Mono i]

lemma input_bij (i : A ⟶ B) [Mono i] (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌)
    (a : Index l) (m : SimplexCategory) :
    Function.Bijective (input (i := i) (F := F) (t := t) (a := a) (m := m)) := by
  have aux (e : Fin 3) (k : SimplexCategoryᵒᵖ) :
      Function.Bijective (fun x : (((weights i).obj (cap.toOrderHom e)).obj k).obj (op m) =>
        (⟨(value i _ _).app _ x,value_in _ e x⟩ :
          {x : B.obj k // e = 0 → ∃ y, i.app k y = x})) := by
    fin_cases e
    · refine ⟨fun x y h => (CategoryTheory.mono_iff_injective (i.app k)).mp inferInstance
        (congrArg Subtype.val h),?_⟩
      intro x
      obtain ⟨y,hy⟩ := x.property rfl
      exact ⟨y,Subtype.ext hy⟩
    · exact ⟨fun _ _ h => congrArg Subtype.val h,fun x => ⟨x.val,rfl⟩⟩
    · exact ⟨fun _ _ h => congrArg Subtype.val h,fun x => ⟨x.val,rfl⟩⟩
  exact aux (t.toOrderHom a) (F.obj a)

def recoverInput (m : SimplexCategory) (x : Input i F t a) :=
  (Equiv.ofBijective _ (input_bij i F t a m)).symm x

lemma recover_input (x : ((base i F t).obj a).obj (op m)) :
    recoverInput m (input (i := i) (F := F) (t := t) (a := a) x) = x :=
  (Equiv.ofBijective _ (input_bij i F t a m)).symm_apply_apply _


namespace Panel
variable (D : Panel i n G hi hg)

/-- Recover the discrete input, apply the coherent crossing action, then transport
the result along the recorded output arrow. -/
def read (z : Record i n k m) (w : Supported z.time z.t) :=
  (G.map z.out).app (op m) (run (D.cross z.F w z.h z.lo z.hi) (recoverInput m z.x))

lemma read_mk (w : Supported p t) (h : Admissible a b s)
    (lo : (t ≫ cut).toOrderHom a = 0) (up : (t ≫ cut).toOrderHom b = 1)
    (x : ((base i F t).obj a).obj (op m)) (v : F.obj b ⟶ k) :
    D.read (Record.mk l F t p a b s h lo up (input (i := i) (F := F) (t := t) (a := a) x) v) w =
      (G.map v).app _ (run (D.cross F w h lo up) x) := by
  dsimp only [read]
  rw [recover_input]

def raw : Raw i n G where
  val := D.read
  respect := by
    intro k m z y e hz hy
    cases e with
    | @reindex l d F t p α a b s h lo up x v =>
      obtain ⟨x,rfl⟩ := (input_bij i F t (α.toOrderHom a) m).2 x
      exact (D.read_mk (F := α.toOrderHom.toFunctor ⋙ F) (supported_pre hy α) h lo up x v).trans
        (by rw [D.reindex (F := F) hy α h lo up]; exact (D.read_mk hy _ _ _ x v).symm)
    | @before l F t p a b c s u r h g d e lo mi up x v =>
      obtain ⟨x,rfl⟩ := (input_bij i F t a m).2 x
      dsimp only at hz hy
      rw [D.read_mk, D.before hz h g d e lo mi up, ← input_carry (i := i) (F := F)
        (t := t) (homOfLE (leEnds h)) x,D.read_mk]
    | @after l F t p a b c s u r h g d e lo mi up x v =>
      obtain ⟨x,rfl⟩ := (input_bij i F t a m).2 x
      dsimp only at hz hy
      rw [D.read_mk,D.after hz h g d e lo mi up,D.read_mk,Functor.map_comp]
      rfl
  restrict := by
    intro k m d z α hz
    obtain ⟨l,F,t,p,a,b,s,h,lo,up,x,v⟩ := z
    obtain ⟨x,rfl⟩ := (input_bij i F t a m).2 x
    change Supported p t at hz
    let g : Admissible a b (s ∘ α.toOrderHom) := ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩
    have e := D.read_mk (F := F) hz g lo up (((base i F t).obj a).map α.op x) v
    erw [input_nat (i := i) (F := F) (t := t) (a := a) x α] at e
    refine e.trans (Eq.trans ?_ (congrArg ((G.obj k).map α.op)
      (D.read_mk (F := F) hz h lo up x v).symm))
    rw [← NatTrans.naturality_apply,D.restrictCross hz h lo up α g]
    let y : (stdSimplex.obj m ⊗ (base i F t).obj a).obj (op m) := (stdSimplex.objEquiv.symm (𝟙 m),x)
    have hn := NatTrans.naturality_apply (D.cross F hz h lo up) α.op y
    refine (congrArg ((G.map v).app (op d)) ?_)
    refine Eq.trans ?_ hn
    change (D.cross F hz h lo up).app _ (stdSimplex.objEquiv.symm (𝟙 d ≫ α),_) =
      (D.cross F hz h lo up).app _ (stdSimplex.objEquiv.symm (α ≫ 𝟙 m),_)
    rw [Category.id_comp,Category.comp_id]
    rfl
  post := by
    intro k k' m z v hz
    dsimp only [read,Record.post]
    rw [Functor.map_comp]
    rfl


lemma generated (w : Supported p t) (h : Admissible a b s)
    (lo : (t ≫ cut).toOrderHom a = 0) (up : (t ≫ cut).toOrderHom b = 1) :
    generate i F w h lo up ≫ D.raw.evaluation.descend.app (F.obj b) = D.cross F w h lo up := by
  ext j x
  let α := stdSimplex.objEquiv x.1
  let g : Admissible a b (s ∘ α.toOrderHom) := ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩
  let z := Record.mk l F t p a b _ g lo up (input (i := i) (F := F) (t := t) (a := a) x.2) (𝟙 _)
  refine (D.raw.desc z w).trans ((D.read_mk (F := F) w g lo up x.2 (𝟙 _)).trans ?_)
  rw [G.map_id,D.restrictCross w h lo up α g]
  change (D.cross F w h lo up).app j (stdSimplex.objEquiv.symm (𝟙 j.unop ≫ α),x.2) = _
  rw [Category.id_comp]
  rfl

lemma act_ext (X : CS.{u} l) (o : Index l → Space.{u})
    (Y : ∀ (a b : Index l) (m : SimplexCategory) (s : Flag l m), Admissible a b s →
      Family m (o a).val (o b).val) (e : X.ob = o)
    (r : ∀ a b m s h, HEq (X.act a b m s h) (Y a b m s h)) : HEq X.act Y := by
  subst o
  exact heq_of_eq (funext fun a => funext fun b => funext fun m => funext fun s =>
    funext fun h => eq_of_heq (r a b m s h))

lemma describes (F : Index l ⥤ SimplexCategoryᵒᵖ) (w : Supported p t) :
    Describes D.raw.evaluation.descend hi hg F w (D.get F t p w) := by
  have e : (D.get F t p w).ob = fun j =>
      place (base i F t) (F ⋙ G) (fun _ => hi _ _) (fun _ => hg _) j
        ((t ≫ cut).toOrderHom j) := by
    funext j
    apply Subtype.ext
    dsimp only
    rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) ((t ≫ cut).toOrderHom j) with h|h
    · rw [h]; exact D.obLow w h
    · rw [h]; exact D.obHigh w h
  refine ⟨e,act_ext _ _ _ e ?_⟩
  intro a b m s h
  have aux (x y : Fin 2) (v : x ≤ y)
      (z : FamilyAt (base i F t) (F ⋙ G) a b x y m)
      (ex : (t ≫ cut).toOrderHom a = x) (ey : (t ≫ cut).toOrderHom b = y)
      (hz : ∀ l u, z l u = D.cross F w h (ex.trans l) (ey.trans u)) :
      HEq ((D.get F t p w).act a b m s h)
        (choose (base i F t) (F ⋙ G) (fun _ => hi _ _) (fun _ => hg _)
          (homOfLE (leEnds h)) x y v z) := by
    fin_cases x <;> fin_cases y
    · exact D.lowAct w h ey
    · exact (adapt_heq _ _ _).trans (heq_of_eq (hz rfl rfl).symm)
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) v)
    · exact D.highAct w h ex
  exact aux _ _ _ _ rfl rfl (fun _ _ => D.generated w h _ _)

end Panel

end

open MonoidalClosed MotMappingCore Mot.MappingCore
variable {N : ℕ}

def sample {T : SSet.{u+1}} {q : ℕ} (v : T ⟶ Mapping Δ[q] simplicialSpaces.{u})
    (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋q⦌) (x : T.obj (op l)) : CS.{u} l :=
  (uncurry (uncurry v)).app (op l) (code F,stdSimplex.objEquiv.symm t,x)

lemma sample_nat {T : SSet.{u+1}} {q : ℕ} (v : T ⟶ Mapping Δ[q] simplicialSpaces.{u})
    (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋q⦌) (x : T.obj (op l)) (α : d ⟶ l) :
    CoherentSimplex.restrict α (sample v F t x) =
      sample v (α.toOrderHom.toFunctor ⋙ F) (α ≫ t) (T.map α.op x) := by
  unfold sample
  generalize uncurry (uncurry v) = z
  let y : (simplexIndex.{u}.op ⊗ (Δ[q] ⊗ T)).obj (op l) :=
    (code F,stdSimplex.objEquiv.symm t,x)
  have e := NatTrans.naturality_apply z α.op y
  change z.app (op d) (simplexIndex.op.map α.op (code F),stdSimplex.objEquiv.symm (α ≫ t),
    T.map α.op x) = CoherentSimplex.restrict α (z.app (op l) y) at e
  rw [code_nat] at e
  exact e.symm

lemma sample_edge {T : SSet.{u+1}} (v : T ⟶ Mapping Δ[2] simplicialSpaces.{u})
    (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋1⦌) (x : T.obj (op l)) (j : Fin 3) :
    sample v F (t ≫ SimplexCategory.δ j) x =
      sample (v ≫ edgeRestriction simplicialSpaces j) F t x := by
  unfold sample edgeRestriction
  rw [uncurry_pre_app,uncurry_natural_left]
  rfl

lemma sample_end {T : SSet.{u+1}} (r : T ⟶ Mapping Δ[1] simplicialSpaces.{u})
    (F : Index l ⥤ SimplexCategoryᵒᵖ) (x : T.obj (op l)) (j : Fin 2)
    (G : Diagrams.{u}) (hg : ObjectKan G)
    (e : atEnd j T ≫ uncurry r = SSet.const (Named (realize G hg))) :
    sample r F (l.const ⦋1⦌ j) x = fromDiagram (F ⋙ G) (fun _ => hg _) := by
  have w := congrArg (fun v => uncurry v) e
  rw [uncurry_natural_left,constName,uncurry_natural_left,name,uncurry_curry] at w
  unfold sample
  generalize uncurry (uncurry r) = z at w ⊢
  let y : (simplexIndex.{u}.op ⊗ T).obj (op l) := (code F,x)
  have a := ConcreteCategory.congr_hom (NatTrans.congr_app w (op l)) y
  change z.app (op l) (code F,stdSimplex.objEquiv.symm (l.const ⦋1⦌ j),x) =
    fromDiagram (indices (code.{u} F) ⋙ G) (fun _ => hg _) at a
  rw [decode] at a
  exact a

structure Data (i : A ⟶ B) (G : Diagrams.{u}) (hi : WeightKan i) (hg : ObjectKan G)
    (N : ℕ) where
  r : Δ[N] ⟶ mappingSpace (Triangle.start (shape i hi)) (Named (realize G hg))
  v : (∂Δ[N] : SSet) ⟶ Mapping Δ[2] simplicialSpaces.{u}
  e2 : v ≫ edgeRestriction simplicialSpaces 2 = SSet.const (Triangle.edge (shape i hi))
  e1 : v ≫ edgeRestriction simplicialSpaces 1 = ∂Δ[N].ι ≫ r ≫ forgetEndpoints _ _

namespace Data
variable (D : Data i G hi hg N)
abbrev diag := D.r ≫ forgetEndpoints _ _
variable {p : l ⟶ ⦋N⦌}

lemma side (F : Index l ⥤ SimplexCategoryᵒᵖ) (q : l ⟶ ⦋1⦌)
    (x : (∂Δ[N] : SSet.{u+1}).obj (op l)) :
    sample D.v F (q ≫ SimplexCategory.δ 2) x =
      fromDiagram (q.toOrderHom.toFunctor.prod' F ⋙ Functor.uncurry.obj (weights i))
        (fun _ => hi _ _) := by
  rw [sample_edge,D.e2,Triangle.edge,shape,Equiv.symm_apply_apply]
  unfold sample
  rw [constName,uncurry_natural_left,name,uncurry_curry,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  change fromDiagram (q.toOrderHom.toFunctor.prod' (indices (code.{u} F)) ⋙
    Functor.uncurry.obj (weights i)) (fun _ => hi _ _) = _
  rw [decode]

lemma overlap (F : Index l ⥤ SimplexCategoryᵒᵖ) (q : l ⟶ ⦋1⦌)
    (x : (∂Δ[N] : SSet.{u+1}).obj (op l)) :
    sample D.v F (q ≫ SimplexCategory.δ 1) x = sample D.diag F q x.val := by
  rw [sample_edge,D.e1]
  unfold sample
  rw [uncurry_natural_left,uncurry_natural_left]
  rfl

lemma start (F : Index l ⥤ SimplexCategoryᵒᵖ) (x : (Δ[N] : SSet.{u+1}).obj (op l)) :
    sample D.diag F (l.const ⦋1⦌ 0) x = fromDiagram (F ⋙ weight A) (fun _ => hi 0 _) := by
  apply sample_end D.diag F x 0 (weight A) (hi 0)
  have e := (MotCategoriesComparison.Hom.sides D.r).1
  refine e.trans ?_
  unfold Triangle.start shape
  rw [cylinderFace]
  rfl

lemma stop (F : Index l ⥤ SimplexCategoryᵒᵖ) (x : (Δ[N] : SSet.{u+1}).obj (op l)) :
    sample D.diag F (l.const ⦋1⦌ 1) x = fromDiagram (F ⋙ G) (fun _ => hg _) :=
  sample_end D.diag F x 1 G hg (MotCategoriesComparison.Hom.sides D.r).2


open Classical in
/-- Use the boundary panel whenever the parameter misses a vertex. Otherwise,
on supported chains, the triangle factors through the diagonal. -/
def get (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌) (p : l ⟶ ⦋N⦌) :=
  if h : ¬ Function.Surjective p.toOrderHom then
    sample D.v F t ⟨stdSimplex.objEquiv.symm p,h⟩
  else sample D.diag F (t ≫ cut) (stdSimplex.objEquiv.symm p)

lemma boundary (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌)
    (p : l ⟶ ⦋N⦌) (h : ¬ Function.Surjective p.toOrderHom) :
    D.get F t p = sample D.v F t ⟨stdSimplex.objEquiv.symm p,h⟩ := by
  unfold get
  rw [dite_eq_left h]

/-- The face 1 equation gives the same value when both panels apply. -/
lemma diagonal (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌)
    (p : l ⟶ ⦋N⦌) (h : ∀ j, t.toOrderHom j ≠ 1) :
    D.get F t p = sample D.diag F (t ≫ cut) (stdSimplex.objEquiv.symm p) := by
  have e : (t ≫ cut) ≫ SimplexCategory.δ 1 = t := by
    ext j : 3
    exact (show ∀ x : Fin 3, x ≠ 1 →
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom (cut.toOrderHom x) = x by decide) _ (h j)
  unfold get
  split
  · rename_i hp
    have r := D.overlap F (t ≫ cut) ⟨stdSimplex.objEquiv.symm p,hp⟩
    rw [e] at r
    exact r
  · rfl


def panel : Panel i ⦋N⦌ G hi hg where
  get F t p _ := D.get F t p
  nat := by
    intro l d F t p w α _
    rcases w with h|h
    · rw [D.diagonal _ _ _ h,D.diagonal _ (α ≫ t) (α ≫ p) (fun _ => h _),sample_nat]
      rfl
    · have e : ¬ Function.Surjective (α ≫ p).toOrderHom :=
        fun g => h (fun j => by obtain ⟨a,ha⟩ := g j; exact ⟨_,ha⟩)
      rw [D.boundary _ _ _ h,D.boundary _ _ _ e,sample_nat]
      rfl
  left := by
    intro l F t p w h
    rcases w with a|a
    · have e : t ≫ cut = l.const ⦋1⦌ 0 := by ext j : 3; exact h j
      have b : t ≫ cap = l.const ⦋1⦌ 0 := by
        ext j : 3
        exact (show ∀ x : Fin 3, x ≠ 1 → cut.toOrderHom x = 0 → cap.toOrderHom x = 0
          by decide) _ (a j) (h j)
      rw [D.diagonal _ _ _ a,e,D.start]
      congr 1
      unfold base
      rw [b]
      exact (endDiagram (weights i) F 0).symm
    · have e : (t ≫ cap) ≫ SimplexCategory.δ 2 = t := by
        ext j : 3
        exact (show ∀ x : Fin 3, cut.toOrderHom x = 0 →
          (SimplexCategory.δ (2 : Fin 3)).toOrderHom (cap.toOrderHom x) = x by decide) _ (h j)
      rw [D.boundary _ _ _ a]
      have eq := D.side F (t ≫ cap) ⟨stdSimplex.objEquiv.symm p,a⟩
      rw [e] at eq
      exact eq
  right := by
    intro l F t p w h
    have a (j) : t.toOrderHom j ≠ 1 :=
      (show ∀ x : Fin 3, cut.toOrderHom x = 1 → x ≠ 1 by decide) _ (h j)
    have e : t ≫ cut = l.const ⦋1⦌ 1 := by ext j : 3; exact h j
    rw [D.diagonal _ _ _ a,e,D.stop]


lemma diag_get (F : Index l ⥤ SimplexCategoryᵒᵖ) (q : l ⟶ ⦋1⦌) (p : l ⟶ ⦋N⦌) :
    D.panel.get F (q ≫ SimplexCategory.δ 1) p (diagSupported p q) =
    sample D.diag F q (stdSimplex.objEquiv.symm p) := by
  change D.get _ _ _ = _
  rw [D.diagonal F (q ≫ SimplexCategory.δ 1) p (fun _ => (show ∀ x : Fin 2,
    (SimplexCategory.δ (1 : Fin 3)).toOrderHom x ≠ 1 by decide) _)]
  have e : (q ≫ SimplexCategory.δ 1) ≫ cut = q := by
    ext j : 3
    exact (show ∀ x : Fin 2, cut.toOrderHom ((SimplexCategory.δ (1 : Fin 3)).toOrderHom x) = x
      by decide) _
  rw [e]

variable [Mono i]
theorem encodes : Encodes i G hi hg D.panel.raw.evaluation.descend D.diag D.v := by
  constructor
  · intro j x
    have e := D.panel.describes (indices x.1)
      (diagSupported (stdSimplex.objEquiv x.2.2) (stdSimplex.objEquiv x.2.1))
    rw [D.diag_get,sample,encode] at e
    exact e
  · intro j x
    let t := stdSimplex.objEquiv x.2.1
    let p := stdSimplex.objEquiv x.2.2.val
    have h : ¬ Function.Surjective p.toOrderHom := x.2.2.property
    have e := D.panel.describes (indices x.1) (t := t) (p := p) (Or.inr h)
    have w : D.panel.get (indices x.1) t p (Or.inr h) =
        sample D.v (indices x.1) t x.2.2 := D.boundary _ _ _ h
    rw [w,sample,encode] at e
    exact e
end Data

/-- Encoding uses only the objectwise Kan witnesses quantified in the conclusion. -/
theorem encodingOfMono (i : A ⟶ B) [Mono i] (G : Diagrams.{u}) : Encoding i G := by
  intro hi hg N r v e2 e1
  let D : Data i G hi hg N := ⟨r,v,e2,e1⟩
  exact ⟨_,D.encodes⟩

end Encode

theorem encoding : Expected.encoding.{u} := by
  intro A B i _ C _
  exact Encode.encodingOfMono i (gamma.obj C)

end GeoVolumeTwo.MotSegalLocality

