import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalFlagResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched

/-!
# Crossing flags for simplicial diagrams

The quotient is taken independently at each index and vertical degree.
The relations commute with the three actions, giving the functor `W`.
The augmentation uses the last lower vertex of each stage.

For the subcomplex calculation, first crop the flag at the common
vertices closest to the cut. Retract the indexing ordinal onto the
vertices seen by this cropped flag. The resulting parameter belongs to
a subcomplex exactly when the quotient class comes from that subcomplex.
To prove injectivity, `fiber` remembers the lifted class as well as this
membership test. Under reindexing, the source retraction followed by
the index map lands in the visible target vertices and covers them.
A monotone partial inverse gives the reverse implication on membership.
The two lifted classes then agree by reindexing along this composite.
-/
open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalFlagResolution
open Mot MotMappingEnriched
variable {X Y : Diagram.{u}} {T U V : SSet.{u}} {j k : SimplexCategoryᵒᵖ}
  {m l n : SimplexCategory}

abbrev Q (X : Diagram.{u}) (T : SSet.{u}) (j : SimplexCategoryᵒᵖ) (m : SimplexCategory) :=
  Quot (Rel X T j m)
abbrev cls (r : Raw X T j m) : Q X T j m := Quot.mk _ r

lemma Rel.vert {r q : Raw X T j m} (d : Rel X T j m r q) (f : l ⟶ m) :
    Rel X T j l (r.vert f) (q.vert f) := by
  cases d with
  | image a J p t h e v x g =>
    exact .image a J p t (s := _ ∘ f.toOrderHom)
      ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩ e v ((X.obj _).map f.op x) g
  | trim r c d hc hd ec vd hw eq =>
    have u := NatTrans.naturality_apply
      (X.map (r.J.map (homOfLE ((r.h.2 0).2.2 hc).1))) f.op r.x
    unfold Raw.vert
    dsimp only
    rw [← u]
    exact .trim (r.vert f) c d (r.h.1 (Fin.zero_le _) hc) (r.h.1 (Fin.zero_le _) hd)
      ec vd ⟨hw.1.comp f.toOrderHom.monotone,fun _ => hw.2 _⟩ (fun _ => eq _)

lemma Rel.post {r q : Raw X T j m} (d : Rel X T j m r q) (f : j ⟶ k) :
    Rel X T k m (r.post f) (q.post f) := by
  cases d with
  | image a J p t h e v x g => exact .image a J p t h e v x (g ≫ f)
  | trim r c d hc hd ec vd hw eq =>
    unfold Raw.post
    dsimp only
    rw [Category.assoc]
    exact .trim (r.post f) c d hc hd ec vd hw eq

lemma Rel.param {r q : Raw X T j m} (d : Rel X T j m r q) (f : T ⟶ U) :
    Rel X U j m (r.param f) (q.param f) := by
  cases d with
  | image a J p t h e v x g =>
    unfold Raw.param
    dsimp only
    rw [NatTrans.naturality_apply]
    exact .image a J p (f.app _ t) h e v x g
  | trim r c d hc hd ec vd hw eq => exact .trim (r.param f) c d hc hd ec vd hw eq

def row (X : Diagram.{u}) (T : SSet.{u}) (j : SimplexCategoryᵒᵖ) : SSet.{u} where
  obj m := Q X T j m.unop
  map f := ↾Quot.map (Raw.vert · f.unop) (fun _ _ h => Rel.vert h _)
  map_id m := by
    ext z
    refine Quot.inductionOn z fun r => ?_
    change cls (r.vert (𝟙 m.unop)) = cls r
    simp [Raw.vert]
  map_comp f g := by
    ext z
    refine Quot.inductionOn z fun r => ?_
    change cls (r.vert (g.unop ≫ f.unop)) = cls ((r.vert f.unop).vert g.unop)
    unfold Raw.vert
    dsimp only
    rw [op_comp,Functor.map_comp]
    rfl

def diagram (X : Diagram.{u}) (T : SSet.{u}) : Diagram.{u} where
  obj := row X T
  map f :=
    { app := fun _ => ↾Quot.map (Raw.post · f) (fun _ _ h => Rel.post h _)
      naturality := by intros; ext z; exact Quot.inductionOn z fun r => rfl }
  map_id j := by
    ext m z
    refine Quot.inductionOn z fun r => ?_
    change cls (r.post (𝟙 j)) = cls r
    simp [Raw.post]
  map_comp f g := by
    ext m z
    refine Quot.inductionOn z fun r => ?_
    change cls (r.post (f ≫ g)) = cls ((r.post f).post g)
    simp [Raw.post]

def W (X : Diagram.{u}) : SSet.{u} ⥤ Diagram.{u} where
  obj := diagram X
  map f :=
    { app := fun j =>
      { app := fun _ => ↾Quot.map (Raw.param · f) (fun _ _ h => Rel.param h _)
        naturality := by intros; ext z; exact Quot.inductionOn z fun r => rfl }
      naturality := by intros; ext m z; exact Quot.inductionOn z fun r => rfl }
  map_id _ := by ext j m z; exact Quot.inductionOn z fun r => rfl
  map_comp _ _ := by ext j m z; exact Quot.inductionOn z fun r => rfl

def descend (d : Data X T Y) : (W X).obj T ⟶ Y where
  app j :=
    { app := fun _ => ↾Quot.lift d.val (fun _ _ h => d.rel h)
      naturality := by
        intro a b f
        ext z
        exact Quot.inductionOn z fun r => d.vert r f.unop }
  naturality := by
    intro j k f
    ext m z
    exact Quot.inductionOn z fun r => d.post r f

lemma hom_ext {F G : (W X).obj T ⟶ Y}
    (h : ∀ {j m} (r : Raw X T j m), (F.app j).app _ (cls r) = (G.app j).app _ (cls r)) :
    F = G := by
  ext j m z
  exact Quot.inductionOn z fun r => h r

def Raw.last (r : Raw X T j m) := lastLower r.p r.h r.e

lemma Raw.last_eq (r : Raw X T j m) (α : m ⟶ r.n)
    (h : ∀ i, IsGreatest {b ∈ r.s i | r.p.toOrderHom b = 0} (α.toOrderHom i)) :
    r.last = α := by
  ext i : 3
  exact (last_spec r.p r.h r.e i).unique (h i)

lemma Raw.separate {n : SimplexCategory} {p : n ⟶ ⦋1⦌} {a b : Index n}
    (ha : p.toOrderHom a = 0) (hb : p.toOrderHom b = 1) : a < b := by
  by_contra! he
  have u := p.toOrderHom.monotone he
  rw [ha,hb] at u
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) u

def eval (r : Raw X T j m) : (X.obj j ⊗ T).obj (op m) :=
  ((X.map r.arrow).app _ r.x,T.map r.last.op r.t)

lemma eval_rel {r q : Raw X T j m} (h : Rel X T j m r q) : eval r = eval q := by
  cases h with
  | image f J p t h e v x g =>
    unfold eval Raw.last
    dsimp only
    erw [last_image p f h e,← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  | trim r c d hc hd ec vd hw eq =>
    have hl : lastLower r.p hw ec = r.last := by
      ext i : 3
      apply (last_spec r.p hw ec i).unique
      have w := last_spec r.p r.h r.e i
      refine ⟨⟨?_,w.1.2⟩,?_⟩
      · rw [eq]
        exact ⟨w.1.1,w.2 ⟨r.h.1 (Fin.zero_le _) hc,ec⟩,(Raw.separate w.1.2 vd).le⟩
      · rintro z ⟨hz,hz'⟩
        rw [eq] at hz
        exact w.2 ⟨hz.1,hz'⟩
    unfold eval Raw.arrow Raw.last
    dsimp only
    rw [hl,← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Functor.map_comp]
    simp only [← Category.assoc,← Functor.map_comp]
    rfl

def evalData (X : Diagram.{u}) (T : SSet.{u}) : Data X T ((tensor X).obj T) where
  val := eval
  rel := eval_rel
  vert := by
    intro j m l r f
    have e : (r.vert f).last = f ≫ r.last :=
      (r.vert f).last_eq _ fun i => last_spec r.p r.h r.e (f.toOrderHom i)
    apply Prod.ext
    · exact NatTrans.naturality_apply (X.map r.arrow) f.op r.x
    · change T.map (r.vert f).last.op r.t = T.map f.op (T.map r.last.op r.t)
      rw [e,← ConcreteCategory.comp_apply,← Functor.map_comp]
      rfl
  post := by
    intro j k m r f
    have e : (r.post f).arrow = r.arrow ≫ f := (Category.assoc _ _ _).symm
    unfold eval
    erw [e,Functor.map_comp]
    rfl

def project (X : Diagram.{u}) : W X ⟶ tensor X where
  app T := descend (evalData X T)
  naturality := by
    intro T U f
    apply hom_ext
    intro j m r
    have h := NatTrans.naturality_apply f r.last.op r.t
    apply Prod.ext
    · rfl
    · exact h.symm

/-- The two common vertices closest to the cut. -/
structure Ends (p : n ⟶ ⦋1⦌) (s : Flag n m) where
  c : Index n
  d : Index n
  left : IsGreatest {i ∈ s 0 | p.toOrderHom i = 0} c
  right : IsLeast {i ∈ s 0 | p.toOrderHom i = 1} d

namespace Ends
variable {p : n ⟶ ⦋1⦌} {s : Flag n m}
instance : Subsingleton (Ends p s) where
  allEq u w := by
    obtain ⟨c,d,h,k⟩ := u
    obtain ⟨a,b,e,v⟩ := w
    cases h.unique e
    cases k.unique v
    rfl

def crop (u : Ends p s) : Flag n m := fun i => s i ∩ Set.Icc u.c u.d

lemma ok (u : Ends p s) (h : Monotone s) : Admissible u.c u.d u.crop := by
  have e := (Raw.separate u.left.1.2 u.right.1.2).le
  exact ⟨fun _ _ ij _ hz => ⟨h ij hz.1,hz.2⟩,fun i =>
    ⟨⟨h (Fin.zero_le i) u.left.1.1,le_rfl,e⟩,⟨h (Fin.zero_le i) u.right.1.1,e,le_rfl⟩,
      fun _ hz => hz.2⟩⟩

def push {p : n ⟶ ⦋1⦌} {s : Flag l m} (f : l ⟶ n) (u : Ends (f ≫ p) s) :
    Ends p (imageFlag f s) where
  c := f.toOrderHom u.c
  d := f.toOrderHom u.d
  left := by
    refine ⟨⟨Set.mem_image_of_mem _ u.left.1.1,u.left.1.2⟩,?_⟩
    rintro _ ⟨⟨z,hz,rfl⟩,he⟩
    exact f.toOrderHom.monotone (u.left.2 ⟨hz,he⟩)
  right := by
    refine ⟨⟨Set.mem_image_of_mem _ u.right.1.1,u.right.1.2⟩,?_⟩
    rintro _ ⟨⟨z,hz,rfl⟩,he⟩
    exact f.toOrderHom.monotone (u.right.2 ⟨hz,he⟩)

lemma crop_push {p : n ⟶ ⦋1⦌} {s : Flag l m} (f : l ⟶ n) (u : Ends (f ≫ p) s)
    (h : Monotone s) : (push f u).crop = imageFlag f u.crop := by
  funext i
  ext z
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hc,hd⟩
    by_cases a : u.c ≤ y
    · by_cases b : y ≤ u.d
      · exact ⟨y,⟨hy,a,b⟩,rfl⟩
      · exact ⟨u.d,((u.ok h).2 i).2.1,le_antisymm (f.toOrderHom.monotone (le_of_not_ge b)) hd⟩
    · exact ⟨u.c,((u.ok h).2 i).1,le_antisymm hc (f.toOrderHom.monotone (le_of_not_ge a))⟩
  · rintro ⟨y,⟨hy,hc,hd⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,f.toOrderHom.monotone hc,f.toOrderHom.monotone hd⟩
end Ends

def Raw.ends (r : Raw X T j m) : Ends r.p r.s := by
  classical
  let S := {i ∈ r.s 0 | r.p.toOrderHom i = 1}.toFinset
  have ne : S.Nonempty := ⟨r.b,Set.mem_toFinset.mpr ⟨(r.h.2 0).2.1,r.v⟩⟩
  exact ⟨_,S.min' ne,last_spec r.p r.h r.e 0,
    Set.mem_toFinset.mp (S.min'_mem _),fun i hi => S.min'_le i (Set.mem_toFinset.mpr hi)⟩

def Raw.coreAt (r : Raw X T j m) (u : Ends r.p r.s) : Raw X T j m :=
  ⟨r.n,r.J,r.p,r.t,u.c,u.d,u.crop,u.ok r.h.1,u.left.1.2,u.right.1.2,
   (X.map (r.J.map (homOfLE ((r.h.2 0).2.2 u.left.1.1).1))).app _ r.x,
   r.J.map (homOfLE ((r.h.2 0).2.2 u.right.1.1).2) ≫ r.g⟩

def Raw.core (r : Raw X T j m) := r.coreAt r.ends

lemma Raw.core_eq (r : Raw X T j m) (u : Ends r.p r.s) : r.core = r.coreAt u := by
  unfold core
  rw [Subsingleton.elim r.ends u]

lemma Raw.cls_core (r : Raw X T j m) : cls r.core = cls r :=
  (Quot.sound (Rel.trim r _ _ r.ends.left.1.1 r.ends.right.1.1 _ _ (r.ends.ok r.h.1)
    (fun _ => rfl))).symm

lemma raw_eq (J : Index n ⥤ SimplexCategoryᵒᵖ) (p : n ⟶ ⦋1⦌) (t : T.obj (op n))
    {a b : Index n} {s w : Flag n m} (h : Admissible a b s) (k : Admissible a b w)
    (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (x : (X.obj (J.obj a)).obj (op m)) (g : J.obj b ⟶ j) (eq : s = w) :
    Raw.mk (X := X) (T := T) n J p t a b s h e v x g = ⟨n,J,p,t,a,b,w,k,e,v,x,g⟩ := by
  cases eq
  rfl

lemma core_trim (r : Raw X T j m) (c d : Index r.n) (hc : c ∈ r.s 0) (hd : d ∈ r.s 0)
    (ec : r.p.toOrderHom c = 0) (vd : r.p.toOrderHom d = 1)
    {w : Flag r.n m} (hw : Admissible c d w) (eq : ∀ i, w i = r.s i ∩ Set.Icc c d) :
    r.core = (Raw.mk (X := X) (T := T) r.n r.J r.p r.t c d w hw ec vd
      ((X.map (r.J.map (homOfLE ((r.h.2 0).2.2 hc).1))).app _ r.x)
      (r.J.map (homOfLE ((r.h.2 0).2.2 hd).2) ≫ r.g)).core := by
  let u := r.ends
  have lo := u.left.2 ⟨hc,ec⟩
  have hi := u.right.2 ⟨hd,vd⟩
  have mid := (Raw.separate u.left.1.2 u.right.1.2).le
  let v : Ends r.p w := ⟨u.c,u.d,by
    rw [eq]
    exact ⟨⟨⟨u.left.1.1,lo,mid.trans hi⟩,u.left.1.2⟩,fun _ h => u.left.2 ⟨h.1.1,h.2⟩⟩,by
    rw [eq]
    exact ⟨⟨⟨u.right.1.1,lo.trans mid,hi⟩,u.right.1.2⟩,fun _ h => u.right.2 ⟨h.1.1,h.2⟩⟩⟩
  have a : v.crop = u.crop := by
    funext i
    unfold Ends.crop
    rw [eq]
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,lo.trans h.2.1,h.2.2.trans hi⟩,h.2⟩⟩
  rw [r.core_eq u,Raw.core_eq _ v]
  unfold Raw.coreAt
  dsimp only
  simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Functor.map_comp,
    ← Category.assoc]
  exact raw_eq _ _ _ _ _ _ _ _ _ a.symm

open MotMappingCore.LongHom (Fixes fix_image retractFlag)
structure Ret (s : Flag n m) where
  f : n ⟶ n
  fix : Fixes f s
  im : ∀ j, ∃ i, f.toOrderHom j ∈ s i

def Raw.ret (r : Raw X T j m) : Ret r.s :=
  let h := retractFlag r.h
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2⟩

lemma pseudo (f : l ⟶ n) : ∃ g : n ⟶ l, f ≫ g ≫ f = f := by
  classical
  let S (i : Index n) := insert (0 : Index l) (Finset.univ.filter (fun j => f.toOrderHom j ≤ i))
  have ne (i) : (S i).Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  let g (i) := (S i).max' (ne i)
  have mem (i) : g i = 0 ∨ f.toOrderHom (g i) ≤ i := by
    simpa [S] using (show g i ∈ S i from Finset.max'_mem _ _)
  have mo : Monotone g := by
    intro i j e
    apply Finset.le_max'
    simp only [S,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (mem i).imp_right (·.trans e)
  refine ⟨SimplexCategory.Hom.mk ⟨g,mo⟩,?_⟩
  ext i : 3
  change f.toOrderHom (g (f.toOrderHom i)) = f.toOrderHom i
  apply le_antisymm
  · exact (mem _).elim (fun e => f.toOrderHom.monotone (e ▸ Fin.zero_le _)) id
  · apply f.toOrderHom.monotone
    apply Finset.le_max'
    simp [S]

lemma Ret.absorb {s : Flag n m} (r : Ret s) {a : n ⟶ n} (ha : Fixes a s) :
    r.f ≫ a = r.f := by
  ext i : 3
  obtain ⟨j,hj⟩ := r.im i
  exact ha j _ hj

lemma Ret.transport {s : Flag l m} (r : Ret s) (f : l ⟶ n) :
    ∃ g : n ⟶ l, Fixes (g ≫ r.f ≫ f) (imageFlag f s) := by
  obtain ⟨g,h⟩ := pseudo (r.f ≫ f)
  refine ⟨g,?_⟩
  rintro i _ ⟨z,hz,rfl⟩
  have w := congrArg (fun a : l ⟶ n => a.toOrderHom z) h
  change (g ≫ r.f ≫ f).toOrderHom (f.toOrderHom (r.f.toOrderHom z)) =
    f.toOrderHom (r.f.toOrderHom z) at w
  rwa [r.fix i _ hz] at w

/-- A reindexing allowing propositional endpoint identifications. -/
structure Over (r q : Raw X T j m) (f : r.n ⟶ q.n) : Prop where
  string : r.J = f.toOrderHom.toFunctor ⋙ q.J
  cut : r.p = f ≫ q.p
  lab : r.t = T.map f.op q.t
  lo : f.toOrderHom r.a = q.a
  hi : f.toOrderHom r.b = q.b
  flag : imageFlag f r.s = q.s
  input : HEq r.x q.x
  output : HEq r.g q.g

private lemma sound_aux (f : l ⟶ n) (I : Index l ⥤ SimplexCategoryᵒᵖ)
    (o : l ⟶ ⦋1⦌) (u : T.obj (op l)) (a b : Index l) (s : Flag l m)
    (h₁ : Admissible a b s) (e : o.toOrderHom a = 0) (v : o.toOrderHom b = 1)
    (x : (X.obj (I.obj a)).obj (op m)) (g : I.obj b ⟶ j)
    (J : Index n ⥤ SimplexCategoryᵒᵖ) (p : n ⟶ ⦋1⦌) (t : T.obj (op n))
    (c d : Index n) (w : Flag n m) (h₂ : Admissible c d w)
    (i : p.toOrderHom c = 0) (k : p.toOrderHom d = 1)
    (y : (X.obj (J.obj c)).obj (op m)) (z : J.obj d ⟶ j)
    (hI : I = f.toOrderHom.toFunctor ⋙ J) (ho : o = f ≫ p) (hu : u = T.map f.op t)
    (hc : f.toOrderHom a = c) (hd : f.toOrderHom b = d) (hw : imageFlag f s = w)
    (hx : HEq x y) (hg : HEq g z) :
    cls (X := X) (T := T) ⟨l,I,o,u,a,b,s,h₁,e,v,x,g⟩ = cls ⟨n,J,p,t,c,d,w,h₂,i,k,y,z⟩ := by
  subst I o u c d w
  cases eq_of_heq hx
  cases eq_of_heq hg
  exact Quot.sound (Rel.image f J p t h₁ e v x g)

lemma Over.sound {r q : Raw X T j m} {f : r.n ⟶ q.n} (h : Over r q f) :
    cls r = cls q :=
  sound_aux f r.J r.p r.t r.a r.b r.s r.h r.e r.v r.x r.g
    q.J q.p q.t q.a q.b q.s q.h q.e q.v q.x q.g
    h.string h.cut h.lab h.lo h.hi h.flag h.input h.output

namespace Raw
variable (r : Raw X T j m) (a : r.n ⟶ r.n) (ha : Fixes a r.s)
include ha in
lemma fix_a : a.toOrderHom r.a = r.a := ha 0 _ (r.h.2 0).1
include ha in
lemma fix_b : a.toOrderHom r.b = r.b := ha 0 _ (r.h.2 0).2.1

def pull (ha : Fixes a r.s) (A : T.Subcomplex) (h : T.map a.op r.t ∈ A.obj _) :
    Raw X A.toSSet j m :=
  ⟨r.n,a.toOrderHom.toFunctor ⋙ r.J,a ≫ r.p,⟨_,h⟩,r.a,r.b,r.s,r.h,
    (congrArg r.p.toOrderHom (r.fix_a a ha)).trans r.e,
    (congrArg r.p.toOrderHom (r.fix_b a ha)).trans r.v,
    cast (congrArg (fun i => (X.obj (r.J.obj i)).obj (op m)) (r.fix_a a ha).symm) r.x,
    cast (congrArg (fun i => r.J.obj i ⟶ j) (r.fix_b a ha).symm) r.g⟩

lemma pull_input (A : T.Subcomplex) (h : T.map a.op r.t ∈ A.obj _) :
    HEq (r.pull a ha A h).x r.x := cast_heq _ _
lemma pull_output (A : T.Subcomplex) (h : T.map a.op r.t ∈ A.obj _) :
    HEq (r.pull a ha A h).g r.g := cast_heq _ _

lemma pull_sound (A : T.Subcomplex) (h : T.map a.op r.t ∈ A.obj _) :
    cls ((r.pull a ha A h).param A.ι) = cls r :=
  Over.sound (f := a) ⟨rfl,rfl,rfl,r.fix_a a ha,r.fix_b a ha,fix_image ha,
    r.pull_input a ha A h,r.pull_output a ha A h⟩

def supported (A : T.Subcomplex) := T.map r.ret.f.op r.t ∈ A.obj _
def liftTo (A : T.Subcomplex) (h : r.supported A) :=
  cls (r.pull r.ret.f r.ret.fix A h)
end Raw

namespace Over
variable {r q : Raw X T j m} {f : r.n ⟶ q.n} (h : Over r q f)

include h in
lemma absorb : (r.ret.f ≫ f) ≫ q.ret.f = r.ret.f ≫ f := by
  ext i : 3
  obtain ⟨z,hz⟩ := r.ret.im i
  exact q.ret.fix z _ (h.flag ▸ Set.mem_image_of_mem f.toOrderHom hz)

include h in
lemma support (A : T.Subcomplex) : r.supported A ↔ q.supported A := by
  have e : T.map r.ret.f.op r.t = T.map (r.ret.f ≫ f).op q.t := by
    rw [h.lab,← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  unfold Raw.supported
  rw [e]
  constructor
  · intro hr
    obtain ⟨g,hg⟩ := r.ret.transport f
    rw [h.flag] at hg
    have k := A.map (q.ret.f ≫ g).op hr
    rw [Set.mem_preimage,← ConcreteCategory.comp_apply,← Functor.map_comp] at k
    have he : (r.ret.f ≫ f).op ≫ (q.ret.f ≫ g).op = q.ret.f.op :=
      congrArg Quiver.Hom.op (q.ret.absorb hg)
    rwa [he] at k
  · intro hq
    have k := A.map (r.ret.f ≫ f).op hq
    rw [Set.mem_preimage,← ConcreteCategory.comp_apply,← Functor.map_comp] at k
    have he : q.ret.f.op ≫ (r.ret.f ≫ f).op = (r.ret.f ≫ f).op :=
      congrArg Quiver.Hom.op h.absorb
    rwa [he] at k

include h in
lemma lift (A : T.Subcomplex) (hr : r.supported A) (hq : q.supported A) :
    r.liftTo A hr = q.liftTo A hq := by
  apply Over.sound (r := r.pull _ r.ret.fix A hr) (q := q.pull _ q.ret.fix A hq) (f := r.ret.f ≫ f)
  constructor
  · change r.ret.f.toOrderHom.toFunctor ⋙ r.J =
      (r.ret.f ≫ f).toOrderHom.toFunctor ⋙ q.ret.f.toOrderHom.toFunctor ⋙ q.J
    rw [h.string]
    exact congrArg (fun a : r.n ⟶ q.n => a.toOrderHom.toFunctor ⋙ q.J) h.absorb.symm
  · change r.ret.f ≫ r.p = (r.ret.f ≫ f) ≫ q.ret.f ≫ q.p
    rw [h.cut,← Category.assoc,← Category.assoc,h.absorb]
  · apply Subtype.ext
    change T.map r.ret.f.op r.t = T.map (r.ret.f ≫ f).op (T.map q.ret.f.op q.t)
    rw [h.lab,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp]
    exact congrArg (fun a : r.n ⟶ q.n => T.map a.op q.t) h.absorb.symm
  · exact (congrArg f.toOrderHom (r.fix_a _ r.ret.fix)).trans h.lo
  · exact (congrArg f.toOrderHom (r.fix_b _ r.ret.fix)).trans h.hi
  · change imageFlag (r.ret.f ≫ f) r.s = q.s
    rw [← h.flag]
    funext i
    exact (Set.image_image f.toOrderHom r.ret.f.toOrderHom (r.s i)).symm.trans (congrArg (Set.image f.toOrderHom)
      (congrFun (fix_image r.ret.fix) i))
  · exact (r.pull_input _ r.ret.fix A hr).trans (h.input.trans (q.pull_input _ q.ret.fix A hq).symm)
  · exact (r.pull_output _ r.ret.fix A hr).trans (h.output.trans (q.pull_output _ q.ret.fix A hq).symm)
end Over

def Trace (A : T.Subcomplex) (z : Q X A.toSSet j m) (r : Raw X T j m) :=
  ∃ h : r.supported A, r.liftTo A h = z

lemma trace_over {r q : Raw X T j m} {f : r.n ⟶ q.n} (h : Over r q f)
    (A : T.Subcomplex) (z : Q X A.toSSet j m) : Trace A z r = Trace A z q := by
  apply propext
  constructor
  · rintro ⟨hr,rfl⟩
    exact ⟨(h.support A).mp hr,(h.lift A hr _).symm⟩
  · rintro ⟨hq,rfl⟩
    exact ⟨(h.support A).mpr hq,h.lift A _ hq⟩

def fiber (A : T.Subcomplex) (z : Q X A.toSSet j m) : Q X T j m → Prop :=
  Quot.lift (fun r => Trace A z r.core) (by
    intro r q h
    cases h with
    | trim r c d hc hd ec vd hw eq =>
      rw [core_trim r c d hc hd ec vd hw eq]
    | image f J p t h e v x g =>
      let u := (Raw.mk (X := X) (T := T) _ (f.toOrderHom.toFunctor ⋙ J) (f ≫ p)
        (T.map f.op t) _ _ _ h e v x g).ends
      rw [Raw.core_eq _ u,Raw.core_eq _ (Ends.push f u)]
      refine trace_over (f := f) ?_ A z
      exact ⟨rfl,rfl,rfl,rfl,rfl,(Ends.crop_push f u h.1).symm,HEq.rfl,HEq.rfl⟩)

lemma fiber_self (A : T.Subcomplex) (z : Q X A.toSSet j m) :
    fiber A z ((((W X).map A.ι).app j).app _ z) := by
  refine Quot.inductionOn z fun r => ?_
  have hr : (r.param A.ι).core.supported A := A.map r.core.ret.f.op r.t.property
  refine show Trace A (cls r) (r.param A.ι).core from ⟨hr,?_⟩
  exact Eq.trans (Over.sound (r := (r.param A.ι).core.pull _
    (r.param A.ι).core.ret.fix A hr) (q := r.core) (f := r.core.ret.f)
    ⟨rfl,rfl,rfl,r.core.fix_a _ r.core.ret.fix,r.core.fix_b _ r.core.ret.fix,
      fix_image r.core.ret.fix,(r.param A.ι).core.pull_input _ _ _ _,
      (r.param A.ι).core.pull_output _ _ _ _⟩) r.cls_core

lemma inj (X : Diagram.{u}) (A : T.Subcomplex) (j m : SimplexCategoryᵒᵖ) :
    Function.Injective ((((W X).map A.ι).app j).app m) := by
  intro x y e
  have h := fiber_self (X := X) (j := j) (m := m.unop) A x
  rw [e] at h
  have uniq (z : Q X T j m.unop) : fiber A x z → fiber A y z → x = y := by
    refine Quot.inductionOn z fun r => ?_
    change Trace A x r.core → Trace A y r.core → x = y
    rintro ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ex.symm.trans ey
  exact uniq _ h (fiber_self A y)

lemma included_iff (A : T.Subcomplex) (r : Raw X T j m) :
    included (W X) A j m (cls r) ↔ r.core.supported A := by
  constructor
  · rintro ⟨z,hz⟩
    have h := fiber_self (X := X) (j := j) (m := m) A z
    rw [hz] at h
    exact (show Trace A z r.core from h).choose
  · intro h
    exact ⟨r.core.liftTo A h,(r.core.pull_sound _ r.core.ret.fix A h).trans r.cls_core⟩

def resolution (X : Diagram.{u}) : Resolution X where
  W := W X
  project := project X
  gen := cls
  surj := by
    intro T j m z
    exact Quot.inductionOn z fun r => ⟨r,rfl⟩
  exact_rel _ _ := Quot.eq
  vert _ _ := rfl
  post _ _ := rfl
  param _ _ := rfl
  formula := by
    intro T j m r a h
    rw [← r.last_eq a h]
    rfl
  descend := by
    intro T Y d
    refine ⟨descend d,fun _ => rfl,?_⟩
    intro F h
    exact hom_ext h
  inj := inj X
  inter := by
    intro T A B j m z
    refine Quot.inductionOn z fun r => ?_
    rw [included_iff,included_iff,included_iff]
    rfl
  union := by
    intro T A B j m z
    refine Quot.inductionOn z fun r => ?_
    rw [included_iff,included_iff,included_iff]
    rfl
  empty := by
    intro T j m z
    refine Quot.inductionOn z fun r => ?_
    rw [included_iff]
    exact fun h => h

theorem existsResolution : Expected.existsResolution.{u} := fun X => ⟨resolution X⟩

namespace Resolution
variable (R : Resolution X)

lemma gen_rel {r q : Raw X T j m} (h : Rel X T j m r q) : R.gen r = R.gen q :=
  (R.exact_rel r q).mpr (.rel _ _ h)

lemma project_gen (r : Raw X T j m) :
    ((R.project.app T).app j).app _ (R.gen r) =
      ((X.map r.arrow).app _ r.x,T.map (lastLower r.p r.h r.e).op r.t) :=
  R.formula r _ (last_spec r.p r.h r.e)

lemma ext_gen {F G : R.W.obj T ⟶ Y}
    (h : ∀ {j m} (r : Raw X T j m), (F.app j).app _ (R.gen r) = (G.app j).app _ (R.gen r)) :
    F = G := by
  ext j m z
  obtain ⟨r,rfl⟩ := R.surj (T := T) (j := j) (m := m.unop) z
  exact h r

def read (F : R.W.obj T ⟶ Y) : Data X T Y where
  val r := (F.app _).app _ (R.gen r)
  rel h := by rw [R.gen_rel h]
  vert r f := by rw [R.vert,NatTrans.naturality_apply]
  post r f := by
    rw [R.post]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality f) _) _

/-- Evaluation on generators and its inverse, for any presentation. -/
def maps : (R.W.obj T ⟶ Y) ≃ Data X T Y where
  toFun := R.read
  invFun d := (R.descend d).choose
  left_inv F := R.ext_gen (R.descend (R.read F)).choose_spec.1
  right_inv d := by
    have h : @Data.val X T Y (R.read (R.descend d).choose) = @d.val := by
      funext j m r
      exact (R.descend d).choose_spec.1 r
    exact (show ∀ a b : Data X T Y, @a.val = @b.val → a = b by
      rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ e
      cases e
      rfl) _ _ h

lemma maps_symm_gen (d : Data X T Y) (r : Raw X T j m) :
    ((R.maps.symm d).app j).app _ (R.gen r) = d.val r :=
  (R.descend d).choose_spec.1 r

end Resolution
end GeoVolumeTwo.MotSegalFlagResolution
