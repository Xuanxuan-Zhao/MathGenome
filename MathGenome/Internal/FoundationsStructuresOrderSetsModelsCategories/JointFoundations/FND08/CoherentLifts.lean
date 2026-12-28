import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentLifts
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Coherent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanProduct
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells

/-! Lifting for the homotopy coherent nerve (FND08-D01-06).

We work directly with chains of subsets. For a set D of included face indices,
a chain missing a vertex of D can be read from a face. A chain containing a
fixed interior vertex throughout can be read by composition. The union of
these conditions defines the subcomplex on which the hom map is prescribed.
We solve all interval problems uniformly, including the proper intervals
where the prescribed subcomplex is the entire hom.
-/
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08.HC
universe u v
namespace Box
set_option backward.isDefEq.respectTransparency false
variable {n m : SimplexCategory} {i j k l : V n} {d e : SimplexCategoryᵒᵖ}
abbrev Ch (i j : V n) (d : SimplexCategoryᵒᵖ) := (hom.{u} i j).obj d
abbrev pts (x : Ch.{u} i j d) (a : V d.unop) := (x.obj a).down.val
abbrev im (f : n ⟶ m) (x : Ch.{u} i j d) : Ch.{u} (f.toOrderHom i) (f.toOrderHom j) d :=
  ((action f).map i j).app d x
abbrev join (x : Ch.{u} i j d) (y : Ch.{u} j k d) : Ch.{u} i k d :=
  (mul i j k).app d (y,x)

lemma ch_ext {x y : Ch.{u} i j d} (h : ∀ a, pts x a = pts y a) : x = y :=
  CategoryTheory.Functor.ext (fun a => ULift.ext (Subtype.ext (h a)))

def Fix (f : n ⟶ n) (x : Ch.{u} i j d) := ∀ a, ∀ b ∈ pts x a, f.toOrderHom b = b
lemma Fix.left {f : n ⟶ n} {x : Ch.{u} i j d} (h : Fix f x) : f.toOrderHom i = i :=
  h 0 i (x.obj 0).down.property.1
lemma Fix.right {f : n ⟶ n} {x : Ch.{u} i j d} (h : Fix f x) : f.toOrderHom j = j :=
  h 0 j (x.obj 0).down.property.2.1

lemma ch_heq {i' j' : V n} {x : Ch.{u} i j d} {y : Ch.{u} i' j' d}
    (hi : i = i') (hj : j = j') (h : ∀ a, pts x a = pts y a) : HEq x y := by
  subst i' j'
  exact heq_of_eq (ch_ext h)

lemma Fix.image {f : n ⟶ n} {x : Ch.{u} i j d} (h : Fix f x) : HEq (im f x) x := by
  apply ch_heq h.left h.right
  intro a
  exact Set.image_congr (h a) |>.trans (Set.image_id _)

lemma projectAux {L : Type} [LinearOrder L] [Fintype L] (s : Set L) (hs : s.Nonempty) :
    ∃ f : L →o L, (∀ a ∈ s, f a = a) ∧ ∀ a, f a ∈ s := by
  classical
  let b := s.toFinset.min' (Set.toFinset_nonempty.mpr hs)
  have hb : b ∈ s := Set.mem_toFinset.mp (Finset.min'_mem _ _)
  have hmin (a) (ha : a ∈ s) : b ≤ a := Finset.min'_le _ _ (Set.mem_toFinset.mpr ha)
  let t (a : L) := (insert b (s ∩ Set.Iic a) : Set _).toFinset
  have ht (a) : (t a).Nonempty := ⟨b, by simp [t]⟩
  let g (a) := (t a).max' (ht a)
  have hg (a) : g a ∈ t a := Finset.max'_mem _ _
  have mono : Monotone g := by
    intro a c hac
    apply Finset.le_max'
    have h := hg a
    simp only [t, Set.mem_toFinset, Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_Iic] at *
    exact h.imp_right fun q => ⟨q.1,q.2.trans hac⟩
  refine ⟨⟨g,mono⟩, ?_, ?_⟩
  · intro a ha
    change g a = a
    apply le_antisymm
    · have h := hg a
      simp only [t, Set.mem_toFinset, Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_Iic] at h
      exact h.elim (fun e => e.symm ▸ hmin a ha) And.right
    · exact Finset.le_max' _ _ (by simp [t,ha])
  · intro a
    change g a ∈ s
    have h := hg a
    simp only [t, Set.mem_toFinset, Set.mem_insert_iff, Set.mem_inter_iff] at h
    exact h.elim (fun e => e.symm ▸ hb) And.left
lemma project (s : Set (V n)) (hs : s.Nonempty) :
    ∃ f : n ⟶ n, (∀ a ∈ s, f.toOrderHom a = a) ∧ ∀ a, f.toOrderHom a ∈ s := by
  obtain ⟨f,h,g⟩ := projectAux s hs
  exact ⟨SimplexCategory.Hom.mk f,h,g⟩

variable {A B : Type v} [S : SimplicialCategory.{u} A] [T : SimplicialCategory.{u} B]
universe w
variable {K : (SSet.stdSimplex.{max u v}.obj n).Subcomplex}
def Ad (K : (SSet.stdSimplex.{w}.obj n).Subcomplex) (f : m ⟶ n) :=
  (SSet.stdSimplex.objEquiv (m := op m)).symm f ∈ K.obj _
def Faces (K : (SSet.stdSimplex.{w}.obj n).Subcomplex) (D : Set (V n)) :=
  ∀ {m} (f : m ⟶ n), Ad K f ↔ ∃ r ∈ D, ∀ a, f.toOrderHom a ≠ r
variable {D : Set (V n)}
def Miss (D : Set (V n)) (x : Ch.{u} i j d) := ∃ r ∈ D, ∀ a, r ∉ pts x a
lemma Miss.proj {K : (SSet.stdSimplex.{w}.obj n).Subcomplex} {x : Ch.{u} i j d} (h : Miss D x) (hd : Faces K D) :
    ∃ f : n ⟶ n, Ad K f ∧ Fix f x := by
  obtain ⟨r,hr,hx⟩ := h
  obtain ⟨f,hf,hg⟩ := project ({r}ᶜ : Set (V n))
    ⟨i, show i ≠ r from fun e => hx 0 (e ▸ (x.obj 0).down.property.1)⟩
  exact ⟨f,(hd f).2 ⟨r,hr,hg⟩,fun a b hb => hf b (show b ≠ r from fun e => hx a (e ▸ hb))⟩

variable (U : K.toSSet ⟶ CoherentNerve A)
def face (f : m ⟶ n) (hf : Ad K f) : SimplicialFunctor.{u} (V m) A :=
  U.app (op m) ⟨SSet.stdSimplex.objEquiv.symm f,hf⟩
lemma face_nat {p : SimplexCategory} (f : m ⟶ n) (hf : Ad K f) (g : p ⟶ m)
    (hg : Ad K (g ≫ f)) : face U (g ≫ f) hg = comp (action g) (face U f hf) :=
  ConcreteCategory.congr_hom (U.naturality g.op) ⟨SSet.stdSimplex.objEquiv.symm f,hf⟩
lemma face_eq {q : SimplexCategory} (f : m ⟶ n) (hf : Ad K f) (g : q ⟶ m)
    (p : q ⟶ n) (hp : Ad K p) (e : g ≫ f = p) :
    face U p hp = comp (action g) (face U f hf) := by
  subst p
  exact face_nat U f hf g hp
abbrev ev (F : SimplicialFunctor.{u} (V n) A) (x : Ch.{u} i j d) :=
  (F.map i j).app d x

lemma ev_congr {i' j' : V n} (F : SimplicialFunctor.{u} (V n) A)
    {x : Ch.{u} i j d} {y : Ch.{u} i' j' d}
    (hi : i = i') (hj : j = j') (h : HEq x y) : HEq (ev F x) (ev F y) := by
  subst i' j'
  rw [eq_of_heq h]
/-- Any two allowed endomaps fixing the chain give the same value.
Precompose both by a monotone projection onto the union of the chain. -/
lemma face_fix {x : Ch.{u} i j d} {f g : n ⟶ n} (hf : Ad K f) (hg : Ad K g)
    (hx : Fix f x) (hy : Fix g x) :
    HEq (ev (face U f hf) x) (ev (face U g hg) x) := by
  obtain ⟨p,hp,hq⟩ := project {b | ∃ a, b ∈ pts x a} ⟨i,0,(x.obj 0).down.property.1⟩
  have fix : Fix p x := fun a b h => hp b ⟨a,h⟩
  have aux (t : n ⟶ n) (ht : Ad K t) (h : Fix t x) :
      ∃ h' : Ad K p, HEq (ev (face U p h') x) (ev (face U t ht) x) := by
    have eq : p ≫ t = p := by
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro b
      obtain ⟨a,ha⟩ := hq b
      exact h a _ ha
    have ad : Ad K p := by rw [← eq]; exact K.map p.op ht
    have he := face_eq U t ht p p ad eq
    refine ⟨ad, ?_⟩
    rw [he]
    exact ev_congr _ fix.left fix.right fix.image
  obtain ⟨_,a⟩ := aux f hf hx
  obtain ⟨_,b⟩ := aux g hg hy
  exact a.symm.trans b

abbrev H (a b : A) (d : SimplexCategoryᵒᵖ) := (S.Hom a b).obj d
abbrev times {a b c : A} (x : H a b d) (y : H b c d) : H a c d :=
  (S.comp a b c).app d (y,x)
lemma times_heq {a b c a' b' c' : A} {x : H a b d} {y : H b c d}
    {x' : H a' b' d} {y' : H b' c' d} (ha : a = a') (hb : b = b') (hc : c = c')
    (hx : HEq x x') (hy : HEq y y') : HEq (times x y) (times x' y') := by
  subst a' b' c'
  rw [eq_of_heq hx,eq_of_heq hy]

lemma ev_join (F : SimplicialFunctor.{u} (V n) A) (x : Ch.{u} i j d) (y : Ch.{u} j k d) :
    ev F (join x y) = times (ev F x) (ev F y) :=
  congrArg (fun f => f.app d (y,x)) (F.map_comp i j k)

structure Data (D : Set (V n)) where
  faces : Faces K D
  ends : 0 ∈ D ∧ Fin.last n.len ∈ D
  obj : V n → A
  agree : ∀ {m} (f : m ⟶ n) (hf : Ad K f) (a : V m), obj (f.toOrderHom a) = (face U f hf).obj a

variable {U} (P : Data U D)
lemma Data.atFix {f : n ⟶ n} (hf : Ad K f) {a : V n} (h : f.toOrderHom a = a) :
    P.obj a = (face U f hf).obj a := (congrArg P.obj h.symm).trans (P.agree f hf a)

def transport {a b a' b' : A} (ha : a = a') (hb : b = b') (x : H a b d) : H a' b' d :=
  ha ▸ hb ▸ x
lemma transport_heq {a b a' b' : A} (ha : a = a') (hb : b = b') (x : H a b d) :
    HEq (transport ha hb x) x := by subst a' b'; rfl

def old (x : Ch.{u} i j d) (h : Miss D x) : H (P.obj i) (P.obj j) d :=
  let q := h.proj P.faces
  let f := q.choose
  let hf := q.choose_spec.1
  let hx := q.choose_spec.2
  transport (P.atFix hf hx.left).symm (P.atFix hf hx.right).symm (ev (face U f hf) x)

lemma old_eq (x : Ch.{u} i j d) (h : Miss D x) {f : n ⟶ n} (hf : Ad K f) (hx : Fix f x) :
    HEq (old P x h) (ev (face U f hf) x) := by
  let q := h.proj P.faces
  exact (transport_heq _ _ _).trans (face_fix U q.choose_spec.1 hf q.choose_spec.2 hx)

lemma old_join (x : Ch.{u} i j d) (y : Ch.{u} j k d) (h : Miss D (join x y))
    (ha : Miss D x) (hb : Miss D y) :
    old P (join x y) h = times (old P x ha) (old P y hb) := by
  obtain ⟨f,hf,hz⟩ := h.proj P.faces
  have hx : Fix f x := fun a b h => hz a b (Or.inl h)
  have hy : Fix f y := fun a b h => hz a b (Or.inr h)
  apply eq_of_heq
  refine (old_eq P _ h hf hz).trans ?_
  rw [ev_join]
  exact (times_heq (P.atFix hf hx.left) (P.atFix hf hx.right) (P.atFix hf hy.right)
    (old_eq P x ha hf hx) (old_eq P y hb hf hy)).symm

lemma missL (h : j < k) (x : Ch.{u} i j d) (he : Fin.last n.len ∈ D) : Miss D x :=
  ⟨_,he,fun a ha => h.not_ge ((Fin.le_last k).trans ((x.obj a).down.property.2.2 ha).2)⟩
lemma missR (h : i < j) (y : Ch.{u} j k d) (he : 0 ∈ D) : Miss D y :=
  ⟨_,he,fun a ha => h.not_ge (((y.obj a).down.property.2.2 ha).1.trans (Fin.zero_le i))⟩

def cut (x : Ch.{u} i k d) (j : V n) (h : ∀ a, j ∈ pts x a) : Ch.{u} i j d where
  obj a := ⟨⟨pts x a ∩ Set.Iic j, ⟨(x.obj a).down.property.1,
    ((x.obj a).down.property.2.2 (h a)).1⟩, ⟨h a,le_refl j⟩,
    fun _ hb => ⟨((x.obj a).down.property.2.2 hb.1).1,hb.2⟩⟩⟩
  map f := homOfLE (show _ ≤ _ from fun _ hb => ⟨leOfHom (x.map f) hb.1,hb.2⟩)
def tailCh (x : Ch.{u} i k d) (j : V n) (h : ∀ a, j ∈ pts x a) : Ch.{u} j k d where
  obj a := ⟨⟨pts x a ∩ Set.Ici j, ⟨h a,le_refl j⟩, ⟨(x.obj a).down.property.2.1,
    ((x.obj a).down.property.2.2 (h a)).2⟩,
    fun _ hb => ⟨hb.2,((x.obj a).down.property.2.2 hb.1).2⟩⟩⟩
  map f := homOfLE (show _ ≤ _ from fun _ hb => ⟨leOfHom (x.map f) hb.1,hb.2⟩)
lemma split_eq (x : Ch.{u} i k d) (j : V n) (h : ∀ a, j ∈ pts x a) :
    join (cut x j h) (tailCh x j h) = x := by
  apply ch_ext
  intro a
  change pts x a ∩ Set.Iic j ∪ pts x a ∩ Set.Ici j = pts x a
  rw [← Set.inter_union_distrib_left, Set.Iic_union_Ici, Set.inter_univ]

lemma join_inj {x x' : Ch.{u} i j d} {y y' : Ch.{u} j k d} (h : join x y = join x' y') :
    x = x' ∧ y = y' := by
  have aux (a : V d.unop) (b : V n) :
      (b ∈ pts x a ∨ b ∈ pts y a) ↔ (b ∈ pts x' a ∨ b ∈ pts y' a) := by
    change b ∈ pts (join x y) a ↔ b ∈ pts (join x' y') a
    rw [h]
  constructor <;> apply ch_ext <;> intro a <;> ext b
  · rcases lt_trichotomy b j with e|rfl|e
    · have hy (z : Ch.{u} j k d) : b ∉ pts z a := fun t => e.not_ge ((z.obj a).down.property.2.2 t).1
      simpa only [hy y, hy y', or_false] using aux a b
    · exact iff_of_true (x.obj a).down.property.2.1 (x'.obj a).down.property.2.1
    · have hx (z : Ch.{u} i j d) : b ∉ pts z a := fun t => e.not_ge ((z.obj a).down.property.2.2 t).2
      exact iff_of_false (hx x) (hx x')
  · rcases lt_trichotomy b j with e|rfl|e
    · have hy (z : Ch.{u} j k d) : b ∉ pts z a := fun t => e.not_ge ((z.obj a).down.property.2.2 t).1
      exact iff_of_false (hy y) (hy y')
    · exact iff_of_true (y.obj a).down.property.1 (y'.obj a).down.property.1
    · have hx (z : Ch.{u} i j d) : b ∉ pts z a := fun t => e.not_ge ((z.obj a).down.property.2.2 t).2
      simpa only [hx x, hx x', false_or] using aux a b

lemma times_assoc {a b c t : A} (x : H a b d) (y : H b c d) (z : H c t d) :
    times x (times y z) = times (times x y) z :=
  congrArg (fun f => f.app d (z,y,x)) (S.assoc a b c t)

abbrev prodVal (ij : i < j) (jk : j < k) (x : Ch.{u} i j d) (y : Ch.{u} j k d) :=
  times (old P x (missL jk x P.ends.2)) (old P y (missR ij y P.ends.1))

/-- For two ordered splitting vertices, split the second segment once more.
Associativity compares the resulting three pieces, even for equal vertices. -/
lemma overlap (ij : i < j) (jk : j < k) (il : i < l) (lk : l < k)
    (x : Ch.{u} i j d) (y : Ch.{u} j k d) (w : Ch.{u} i l d) (z : Ch.{u} l k d)
    (eq : join x y = join w z) (jl : j ≤ l) :
    prodVal P ij jk x y = prodVal P il lk w z := by
  have h (a) : l ∈ pts y a := by
    have hl : l ∈ pts (join x y) a := eq.symm ▸ show l ∈ pts (join w z) a from Or.inr (z.obj a).down.property.1
    rcases hl with hl|hl
    · exact (le_antisymm ((x.obj a).down.property.2.2 hl).2 jl).symm ▸ (y.obj a).down.property.1
    · exact hl
  let b := cut y l h
  let c := tailCh y l h
  have ey : join b c = y := split_eq y l h
  have e : join (join x b) c = join w z := by
    rw [← eq, ← ey]
    exact ch_ext fun a => Set.union_assoc _ _ _
  obtain ⟨rfl,rfl⟩ := join_inj e
  rw [← ey]
  unfold prodVal
  rw [old_join P b c _ (missR ij b P.ends.1) (missR il c P.ends.1),
      old_join P x b _ (missL jk x P.ends.2) (missR ij b P.ends.1), times_assoc]

abbrev res (g : d ⟶ e) (x : Ch.{u} i j d) : Ch.{u} i j e := (hom i j).map g x
lemma Miss.res {x : Ch.{u} i j d} (h : Miss D x) (g : d ⟶ e) : Miss D (Box.res g x) := by
  obtain ⟨r,hr,t⟩ := h
  exact ⟨r,hr, fun a => t (g.unop.toOrderHom a)⟩

/-- On the end interval the two alternatives are the zero and one facets.
For a boundary in dimension one neither alternative holds on the end
interval, so its lift is just the choice of an edge over the target edge. -/
def domain (D : Set (V n)) (i k : V n) : (hom.{u} i k).Subcomplex where
  obj d := {x | Miss D x ∨ ∃ j, i < j ∧ j < k ∧ ∀ a, j ∈ pts x a}
  map g := by
    rintro x (h|⟨j,a,b,h⟩)
    · exact Or.inl (h.res g)
    · exact Or.inr ⟨j,a,b,fun t => h (g.unop.toOrderHom t)⟩

def Val (x : Ch.{u} i k d) (z : H (P.obj i) (P.obj k) d) :=
  (∀ h : Miss D x, z = old P x h) ∧
  ∀ {j} (ij : i < j) (jk : j < k) (a : Ch.{u} i j d) (b : Ch.{u} j k d),
    x = join a b → z = prodVal P ij jk a b

lemma hasVal (x : Ch.{u} i k d) (hx : x ∈ (domain D i k).obj d) : ∃ z, Val P x z := by
  rcases hx with h|⟨j,ij,jk,h⟩
  · refine ⟨old P x h,fun _ => rfl,?_⟩
    rintro j ij jk a b rfl
    exact old_join P a b h _ _
  · let a := cut x j h
    let b := tailCh x j h
    have e : join a b = x := split_eq x j h
    refine ⟨prodVal P ij jk a b,?_,?_⟩
    · intro hm
      revert hm
      rw [← e]
      exact fun hm => (old_join P a b hm _ _).symm
    · intro l il lk c z eh
      rcases le_total j l with h'|h'
      · exact overlap P ij jk il lk a b c z (e.trans eh) h'
      · exact (overlap P il lk ij jk c z a b (e.trans eh).symm h').symm

lemma res_heq {a b a' b' : A} (ha : a = a') (hb : b = b')
    {x : H a b d} {y : H a' b' d} (h : HEq x y) (g : d ⟶ e) :
    HEq ((S.Hom a b).map g x) ((S.Hom a' b').map g y) := by
  subst a' b'
  rw [eq_of_heq h]

lemma old_nat (x : Ch.{u} i j d) (h : Miss D x) (g : d ⟶ e) :
    old P (res g x) (h.res g) = (S.Hom _ _).map g (old P x h) := by
  obtain ⟨f,hf,hx⟩ := h.proj P.faces
  have hy : Fix f (res g x) := fun a => hx (g.unop.toOrderHom a)
  apply eq_of_heq
  refine (old_eq P _ _ hf hy).trans ?_
  refine HEq.trans ?_ (res_heq (P.atFix hf hx.left) (P.atFix hf hx.right)
    (old_eq P x h hf hx) g).symm
  exact heq_of_eq (ConcreteCategory.congr_hom (((face U f hf).map i j).naturality g) x)

def partialMap (i k : V n) : (domain D i k).toSSet ⟶ S.Hom (P.obj i) (P.obj k) where
  app _ := ↾fun x => (hasVal P x.val x.property).choose
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,hx⟩
    change (hasVal P (res g x) ((domain D i k).map g hx)).choose =
      (S.Hom _ _).map g (hasVal P x hx).choose
    have v := (hasVal P x hx).choose_spec
    have w := (hasVal P (res g x) ((domain D i k).map g hx)).choose_spec
    rcases hx with h|⟨j,ij,jk,h⟩
    · rw [v.1 h,w.1 (h.res g),old_nat]
    · let a := cut x j h
      let b := tailCh x j h
      have eq : x = join a b := (split_eq x j h).symm
      rw [v.2 ij jk a b eq,w.2 ij jk (res g a) (res g b) (congrArg (res g) eq)]
      unfold prodVal
      rw [old_nat P a (missL jk a P.ends.2),old_nat P b (missR ij b P.ends.1)]
      exact congrArg (fun f => f (old P b (missR ij b P.ends.1),old P a (missL jk a P.ends.2)))
        ((S.comp (P.obj i) (P.obj j) (P.obj k)).naturality g)

variable (F : SimplicialFunctor A B) (G : SimplicialFunctor.{u} (V n) B)
abbrev send {a b : A} (x : H a b d) := (F.map a b).app d x
lemma send_heq {a b a' b' : A} (ha : a = a') (hb : b = b')
    {x : H a b d} {y : H a' b' d} (h : HEq x y) :
    HEq (send F x) (send F y) := by
  subst a' b'
  rw [eq_of_heq h]

structure Over : Prop where
  onObj : ∀ i, F.obj (P.obj i) = G.obj i
  onFace : ∀ {m} (f : m ⟶ n) (hf : Ad K f), comp (face U f hf) F = comp (action f) G

variable {P F G}
lemma over_old (R : Over P F G) (x : Ch.{u} i j d) (h : Miss D x) :
    HEq (send F (old P x h)) (ev G x) := by
  obtain ⟨f,hf,hx⟩ := h.proj P.faces
  refine (send_heq F (P.atFix hf hx.left) (P.atFix hf hx.right) (old_eq P x h hf hx)).trans ?_
  change HEq (ev (comp (face U f hf) F) x) _
  rw [R.onFace]
  exact ev_congr G hx.left hx.right hx.image

lemma over_partial (R : Over P F G) (x : Ch.{u} i k d) (h : x ∈ (domain D i k).obj d) :
    HEq (send F ((partialMap P i k).app d ⟨x,h⟩)) (ev G x) := by
  change HEq (send F (hasVal P x h).choose) _
  have v := (hasVal P x h).choose_spec
  rcases h with h|⟨j,ij,jk,h⟩
  · rw [v.1 h]
    exact over_old R x h
  · let a := cut x j h
    let b := tailCh x j h
    have eq : x = join a b := (split_eq x j h).symm
    rw [v.2 ij jk a b eq]
    have hv : ev G x = times (ev G a) (ev G b) := (congrArg (ev G) eq).trans (ev_join G a b)
    rw [hv]
    have hh : send F (prodVal P ij jk a b) =
        times (send F (old P a (missL jk a P.ends.2))) (send F (old P b (missR ij b P.ends.1))) :=
      congrArg (fun f => f.app d (old P b (missR ij b P.ends.1),old P a (missL jk a P.ends.2)))
        (F.map_comp (P.obj i) (P.obj j) (P.obj k))
    rw [hh]
    exact times_heq (R.onObj i) (R.onObj j) (R.onObj k) (over_old R a _) (over_old R b _)

lemma lift_aux {X : SSet.{u}} (L : X.Subcomplex) {a b c t : B} (ha : a = c) (hb : b = t)
    {Y : SSet.{u}} (p : Y ⟶ T.Hom a b) (q : L.toSSet ⟶ Y) (r : X ⟶ T.Hom c t)
    (h : ∀ d (x : L.toSSet.obj d), HEq (p.app d (q.app d x)) (r.app d x.val))
    (hl : HasLiftingProperty L.ι p) :
    ∃ s : X ⟶ Y, L.ι ≫ s = q ∧ HEq (s ≫ p) r := by
  subst c t
  have sq : CommSq q L.ι p r := by
    constructor
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    exact fun x => eq_of_heq (h d x)
  exact ⟨sq.lift,sq.fac_left,heq_of_eq sq.fac_right⟩


lemma retractLift {X Y E B : SSet.{u}} (L : X.Subcomplex) (M : Y.Subcomplex)
    (r : Y ⟶ X) (s : X ⟶ Y) (hs : s ≫ r = 𝟙 X)
    (hr : ∀ d (x : Y.obj d), x ∈ M.obj d → r.app d x ∈ L.obj d)
    (ht : ∀ d (x : X.obj d), x ∈ L.obj d → s.app d x ∈ M.obj d)
    (p : E ⟶ B) (hp : HasLiftingProperty M.ι p) : HasLiftingProperty L.ι p := by
  let a : M.toSSet ⟶ L.toSSet := SSet.Subcomplex.lift (M.ι ≫ r) (by
    rintro d _ ⟨x,rfl⟩
    exact hr d x.val x.property)
  let b : L.toSSet ⟶ M.toSSet := SSet.Subcomplex.lift (L.ι ≫ s) (by
    rintro d _ ⟨x,rfl⟩
    exact ht d x.val x.property)
  have ha : a ≫ L.ι = M.ι ≫ r := rfl
  have hb : b ≫ M.ι = L.ι ≫ s := rfl
  have hab : b ≫ a = 𝟙 _ := by
    apply (cancel_mono L.ι).mp
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, hs, Category.comp_id, Category.id_comp]
  constructor
  intro f g sq
  have sq' : CommSq (a ≫ f) M.ι p (r ≫ g) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ha, Category.assoc]⟩
  exact ⟨⟨⟨s ≫ sq'.lift, by rw [← Category.assoc, ← hb, Category.assoc, sq'.fac_left,
    ← Category.assoc, hab, Category.id_comp], by rw [Category.assoc, sq'.fac_right,
    ← Category.assoc, hs, Category.id_comp]⟩⟩⟩

def addAt (k : V n) (i j : V n) : hom.{u} i j ⊗ Δ[1] ⟶ hom i j where
  app d := ↾fun x => {
    obj a := ⟨⟨pts x.1 a ∪ {b | b = k ∧ i < b ∧ b < j ∧ SSet.stdSimplex.asOrderHom x.2 a = 1},
      Or.inl (x.1.obj a).down.property.1, Or.inl (x.1.obj a).down.property.2.1, by
        rintro b (h|h)
        · exact (x.1.obj a).down.property.2.2 h
        · exact ⟨h.2.1.le,h.2.2.1.le⟩⟩⟩
    map {a b} f := homOfLE (by
      rintro t (h|⟨e,hi,hj,h⟩)
      · exact Or.inl (leOfHom (x.1.map f) h)
      · refine Or.inr ⟨e,hi,hj,?_⟩
        have ht := (SSet.stdSimplex.asOrderHom x.2).monotone (leOfHom f)
        rw [h] at ht
        exact le_antisymm (Fin.le_last _) ht) }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ch_ext fun _ => rfl

def zeroEnd (X : SSet.{u}) : X ⟶ X ⊗ Δ[1] where
  app _ := ↾fun x => (x, SSet.stdSimplex.objMk (OrderHom.const _ 0))
  naturality _ _ _ := rfl

/-- Add k at time one and leave the chain unchanged at time zero.
This exhibits the open box inclusion as a retract of the pushout product
of itself with the endpoint inclusion. At n = 2 the only prescribed facet
of the end interval is the composition endpoint. -/
lemma boxLift (k : V n) (h0 : 0 < k) (hn : k < Fin.last n.len)
    {E B : SSet.{u}} (p : E ⟶ B) (hp : IsKanFibration p) (i j : V n) :
    HasLiftingProperty (domain {k}ᶜ i j).ι p := by
  let L := domain.{u} {k}ᶜ i j
  apply retractLift L (L.unionProd Λ[1,(1 : Fin 2)]) (addAt k i j) (zeroEnd _) _ _ _ p
  · exact kanProductHorn L.ι p hp 0 1 (SSet.Subcomplex.unionProd.pushoutObjObj L Λ[1,(1 : Fin 2)])
  · apply Specs.JointFoundations.FND08.HC.hom_ext
    intro d x a
    change pts x a ∪ {b | b = k ∧ i < b ∧ b < j ∧ (0 : Fin 2) = 1} = pts x a
    simp
  · intro d x hx
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).mp hx with h|h
    · by_cases hi : i < k
      · by_cases hj : k < j
        · refine Or.inr ⟨k,hi,hj,fun a => Or.inr ⟨rfl,hi,hj,?_⟩⟩
          by_contra he
          apply h
          rw [Set.eq_univ_iff_forall]
          intro t
          fin_cases t
          · exact Or.inl ⟨a,by exact (show ∀ z : Fin 2, z ≠ 1 → z = 0 by decide) _ he⟩
          · exact Or.inr rfl
        · exact Or.inl (missL (lt_of_le_of_lt (le_of_not_gt hj) hn) _ hn.ne')
      · exact Or.inl (missR (lt_of_lt_of_le h0 (le_of_not_gt hi)) _ h0.ne)
    · rcases h with ⟨r,hr,h⟩|⟨r,hr,hr',h⟩
      · exact Or.inl ⟨r,hr,fun a t => t.elim (h a) (fun e => hr e.1)⟩
      · exact Or.inr ⟨r,hr,hr',fun a => Or.inl (h a)⟩
  · intro d x h
    exact (SSet.Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inr h)

lemma fun_ext {F G : SimplicialFunctor.{u} (V n) A} (h : ∀ i, F.obj i = G.obj i)
    (he : ∀ i j, HEq (F.map i j) (G.map i j)) : F = G := by
  apply functor_ext (funext h)
  cases F with | mk a f =>
    cases G with | mk b g =>
      have hab : a = b := funext h
      subst b
      exact heq_of_eq (funext fun i => funext fun j => eq_of_heq (he i j))

lemma nat_heq {X : SSet.{u}} {a b c t : A} (ha : a = c) (hb : b = t)
    {f : X ⟶ S.Hom a b} {g : X ⟶ S.Hom c t}
    (h : ∀ d x, HEq (f.app d x) (g.app d x)) : HEq f g := by
  subst c t
  apply heq_of_eq
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  exact fun x => eq_of_heq (h d x)

variable (P)
structure Extension where
  map : ∀ i j, hom.{u} i j ⟶ S.Hom (P.obj i) (P.obj j)
  agrees : ∀ i j, (domain D i j).ι ≫ map i j = partialMap P i j

variable {P} (M : Extension P)
lemma Extension.val (x : Ch.{u} i j d) (h : x ∈ (domain D i j).obj d) :
    Val P x ((M.map i j).app d x) := by
  have e : (M.map i j).app d x = (hasVal P x h).choose :=
    congrArg (fun f => f.app d ⟨x,h⟩) (M.agrees i j)
  rw [e]
  exact (hasVal P x h).choose_spec

lemma Extension.miss (x : Ch.{u} i j d) (h : Miss D x) :
    (M.map i j).app d x = old P x h := (M.val x (Or.inl h)).1 h

lemma Extension.atFace (f : m ⟶ n) (hf : Ad K f) {a b : V m} (x : Ch.{u} a b d) :
    HEq ((M.map _ _).app d (im f x)) (ev (face U f hf) x) := by
  obtain ⟨r,hr,h⟩ := (P.faces f).mp hf
  obtain ⟨g,hg,hg'⟩ := project (Set.range f.toOrderHom) ⟨_,0,rfl⟩
  have ad : Ad K g := (P.faces g).mpr ⟨r,hr,by
    intro a
    obtain ⟨b,e⟩ := hg' a
    rw [← e]
    exact h b⟩
  have fix : Fix g (im f x) := by
    rintro t c ⟨b,_,rfl⟩
    exact hg _ ⟨b,rfl⟩
  have hm : Miss D (im f x) := by
    refine ⟨r,hr,?_⟩
    rintro t ⟨b,_,e⟩
    exact h b e
  have eq : f ≫ g = f := SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ fun b => hg _ ⟨b,rfl⟩)
  rw [M.miss _ hm,face_eq U g ad f f hf eq]
  exact old_eq P _ hm ad fix

lemma Extension.unit (hn : 0 < n.len) (i : V n) :
    one.{u} i ≫ M.map i i = S.id (P.obj i) := by
  let f := SimplexCategory.Hom.mk (OrderHom.const (V n) i) (a := n) (b := n)
  have hf : Ad K f := by
    apply (P.faces f).mpr
    by_cases h : i = 0
    · exact ⟨_,P.ends.2,fun _ => show i ≠ Fin.last n.len by rw [h]; exact Fin.ne_of_val_ne (Nat.ne_of_lt hn)⟩
    · exact ⟨_,P.ends.1,fun _ => h⟩
  have he : P.obj i = (face U f hf).obj i := P.agree f hf i
  have ee : HEq (one i ≫ M.map i i) (one i ≫ (face U f hf).map i i) := by
    apply nat_heq he he
    intro d x
    have e := M.atFace f hf ((one i).app d x)
    have hi : im f ((one i).app d x) = (one i).app d x :=
      ch_ext (fun _ => Set.image_singleton)
    rw [hi] at e
    exact e
  have idh : ∀ (a b : A), a = b → HEq (S.id a) (S.id b) := by rintro a _ rfl; rfl
  exact eq_of_heq (ee.trans ((heq_of_eq ((face U f hf).map_id i)).trans (idh _ _ he.symm)))

lemma join_right (x : Ch.{u} i j d) (y : Ch.{u} j j d) : join x y = x := by
  apply ch_ext
  intro a
  apply Set.union_eq_self_of_subset_right
  dsimp only
  rw [coherentSingleton j (y.obj a)]
  exact Set.singleton_subset_iff.mpr (x.obj a).down.property.2.1
lemma join_left (x : Ch.{u} i i d) (y : Ch.{u} i j d) : join x y = y := by
  apply ch_ext
  intro a
  apply Set.union_eq_self_of_subset_left
  dsimp only
  rw [coherentSingleton i (x.obj a)]
  exact Set.singleton_subset_iff.mpr (y.obj a).down.property.1

lemma Extension.unit_app (hn : 0 < n.len) (x : Ch.{u} i i d)
    (t : (𝟙_ SSet.{u}).obj d) :
    (M.map i i).app d x = (S.id (P.obj i)).app d t := by
  have h : x = (one i).app d t := by
    apply ch_ext
    intro a
    unfold pts
    rw [coherentSingleton i (x.obj a)]
    rfl
  rw [h]
  exact congrArg (fun f => f.app d t) (M.unit hn i)

def Extension.simplex (hn : 0 < n.len) : SimplicialFunctor.{u} (V n) A where
  obj := P.obj
  map := M.map
  map_id := M.unit hn
  map_comp i j k := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨y,x⟩
    change (M.map i k).app d (join x y) = times ((M.map i j).app d x) ((M.map j k).app d y)
    have ij := ((x.obj 0).down.property.2.2 (x.obj 0).down.property.2.1).1
    have jk := ((y.obj 0).down.property.2.2 (y.obj 0).down.property.2.1).1
    rcases ij.eq_or_lt with rfl|ij
    · rw [join_left,M.unit_app hn x PUnit.unit]
      exact (congrArg (fun f => f.app d ((M.map i k).app d y))
        (S.right_unit (P.obj i) (P.obj k))).symm
    rcases jk.eq_or_lt with rfl|jk
    · rw [join_right,M.unit_app hn y PUnit.unit]
      exact (congrArg (fun f => f.app d ((M.map i j).app d x))
        (S.left_unit (P.obj i) (P.obj j))).symm
    rw [M.miss x (missL jk x P.ends.2), M.miss y (missR ij y P.ends.1)]
    exact (M.val (join x y) (Or.inr ⟨j,ij,jk,fun a => Or.inl (x.obj a).down.property.2.1⟩)).2 ij jk x y rfl

lemma Extension.restrict (hn : 0 < n.len) :
    K.ι ≫ (SSet.yonedaEquiv (X := CoherentNerve A) (n := n)).symm (M.simplex hn) = U := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x,h⟩
  let f := SSet.stdSimplex.objEquiv x
  have hf : Ad K f := h
  change comp (action f) (M.simplex hn) = face U f hf
  apply fun_ext (P.agree f hf)
  intro i j
  apply nat_heq (P.agree f hf i) (P.agree f hf j)
  exact fun _ x => M.atFace f hf x

def vertex (i : V n) : n ⟶ n := SimplexCategory.Hom.mk (OrderHom.const _ i)
lemma vertex_ad {K : (SSet.stdSimplex.{w}.obj n).Subcomplex} (hd : Faces K D) (he : 0 ∈ D ∧ Fin.last n.len ∈ D)
    (hn : 0 < n.len) (i : V n) : Ad K (vertex i) := by
  apply (hd _).mpr
  by_cases h : i = 0
  · exact ⟨_,he.2,fun _ => show i ≠ Fin.last n.len by rw [h]; exact Fin.ne_of_val_ne (Nat.ne_of_lt hn)⟩
  · exact ⟨_,he.1,fun _ => h⟩

def mkData (U : K.toSSet ⟶ CoherentNerve A) (hd : Faces K D)
    (he : 0 ∈ D ∧ Fin.last n.len ∈ D) (hn : 0 < n.len) : Data U D where
  faces := hd
  ends := he
  obj i := (face U (vertex i) (vertex_ad hd he hn i)).obj 0
  agree {m} f hf a := by
    let c : n ⟶ m := SimplexCategory.Hom.mk (OrderHom.const _ a)
    exact congrArg (fun X => X.obj 0) (face_eq U f hf c (vertex (f.toOrderHom a))
      (vertex_ad hd he hn _) rfl)

/-- Solve the relative lifting problem by extending the prescribed maps
over the target hom maps. The face and composition equations hold on the
prescribed domains and hence for every choice of these extensions. -/
lemma fill (F : SimplicialFunctor A B) (K : (SSet.stdSimplex.{max u v}.obj n).Subcomplex)
    (hd : Faces K D) (he : 0 ∈ D ∧ Fin.last n.len ∈ D) (hn : 0 < n.len)
    (hl : ∀ i j a b, HasLiftingProperty (domain D i j).ι (F.map a b)) :
    HasLiftingProperty K.ι (CoherentNerveMap F) := by
  constructor
  intro U g sq
  let G : SimplicialFunctor.{u} (V n) B := SSet.yonedaEquiv g
  have eg : g = (SSet.yonedaEquiv (X := CoherentNerve B) (n := n)).symm G :=
    (SSet.yonedaEquiv.symm_apply_apply g).symm
  let P := mkData U hd he hn
  have hf {m} (f : m ⟶ n) (h : Ad K f) : comp (face U f h) F = comp (action f) G := by
    have e := sq.w
    rw [eg] at e
    exact congrArg (fun p => p.app (op m) ⟨SSet.stdSimplex.objEquiv.symm f,h⟩) e
  have R : Over P F G := ⟨fun i => congrArg (fun X => X.obj 0)
    (hf (vertex i) (vertex_ad hd he hn i)), hf⟩
  have aux (i j : V n) := lift_aux (domain D i j) (R.onObj i) (R.onObj j)
    (F.map (P.obj i) (P.obj j)) (partialMap P i j) (G.map i j)
    (fun _ x => over_partial R x.val x.property) (hl i j _ _)
  choose s hs ht using aux
  let M : Extension P := ⟨s,hs⟩
  have e : comp (M.simplex hn) F = G := fun_ext R.onObj ht
  refine ⟨⟨⟨_,M.restrict hn,?_⟩⟩⟩
  rw [SSet.yonedaEquiv_symm_comp,eg]
  exact congrArg (SSet.yonedaEquiv (X := CoherentNerve B) (n := n)).symm e

lemma inner (F : SimplicialFunctor A B) (hp : ∀ a b, IsKanFibration (F.map a b)) :
    IsInnerFibration (CoherentNerveMap F) := by
  constructor
  rintro _ _ _ ⟨k,h0,hn⟩
  refine fill (n := ⦋_⦌) F _ (D := {k}ᶜ) ?_ ⟨h0.ne,hn.ne'⟩ (by simp) (fun i j a b =>
    boxLift k h0 hn _ (hp a b) i j)
  intro m f
  change Set.range f.toOrderHom ∪ {k} ≠ Set.univ ↔ _
  simp only [ne_eq,Set.eq_univ_iff_forall,Set.mem_union,Set.mem_range,Set.mem_singleton_iff,
    Set.mem_compl_iff,not_forall,not_or,not_exists]
  exact exists_congr fun _ => and_comm


def constSimplex (a : A) (n : SimplexCategory) : SimplicialFunctor.{u} (V n) A where
  obj _ := a
  map _ _ := isTerminalTensorUnit.from _ ≫ S.id a
  map_id i := by
    rw [← Category.assoc]
    exact (congrArg (fun f => f ≫ S.id a) (isTerminalTensorUnit.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  map_comp i j k := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    have h := congrArg (fun f => f.app d ((S.id a).app d PUnit.unit)) (S.left_unit a a)
    exact h.symm

lemma zero_ext (X Y : SimplicialFunctor.{u} (V ⦋0⦌) A) (h : X.obj 0 = Y.obj 0) : X = Y := by
  let : Subsingleton (V ⦋0⦌) := inferInstanceAs (Subsingleton (Fin 1))
  apply fun_ext
  · intro i
    rw [Subsingleton.elim i 0,h]
  intro i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  apply nat_heq h h
  intro d x
  have aux (Z : SimplicialFunctor.{u} (V ⦋0⦌) A) :
      ev Z x = (S.id (Z.obj 0)).app d PUnit.unit := by
    have hx : x = (one (n := ⦋0⦌) 0).app d PUnit.unit := by
      apply ch_ext
      intro a
      unfold pts
      rw [coherentSingleton _ (x.obj a)]
      rfl
    rw [hx]
    exact congrArg (fun f => f.app d PUnit.unit) (Z.map_id 0)
  change HEq (ev X x) (ev Y x)
  rw [aux,aux,h]

lemma zero_lift (F : SimplicialFunctor A B) (hs : Function.Surjective F.obj) :
    HasLiftingProperty (BoundaryInclusion 0) (CoherentNerveMap F) := by
  constructor
  intro U g sq
  let G : SimplicialFunctor.{u} (V ⦋0⦌) B := SSet.yonedaEquiv g
  obtain ⟨a,ha⟩ := hs (G.obj 0)
  let X := constSimplex a ⦋0⦌
  have h : comp X F = G := zero_ext _ _ ha
  refine ⟨⟨⟨(SSet.yonedaEquiv (X := CoherentNerve A) (n := ⦋0⦌)).symm X,?_,?_⟩⟩⟩
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x,hx⟩
    rw [SSet.boundary_zero] at hx
    exact False.elim hx
  · rw [SSet.yonedaEquiv_symm_comp]
    exact SSet.yonedaEquiv.symm_apply_eq.mpr h

@[instance_reducible] def point : SimplicialCategory.{u} PUnit.{v+1} where
  Hom _ _ := ⊤_ SSet
  id _ := terminal.from _
  comp _ _ _ := terminal.from _
  left_unit _ _ := terminalIsTerminal.hom_ext _ _
  right_unit _ _ := terminalIsTerminal.hom_ext _ _
  assoc _ _ _ _ := terminalIsTerminal.hom_ext _ _

section
local instance : SimplicialCategory.{u} PUnit.{v+1} := point
def collapse (A : Type v) [S : SimplicialCategory.{u} A] :
    SimplicialFunctor.{u} A PUnit.{v+1} where
  obj _ := PUnit.unit
  map _ _ := terminal.from _
  map_id _ := terminalIsTerminal.hom_ext _ _
  map_comp _ _ _ := terminalIsTerminal.hom_ext _ _

lemma point_unique (x y : SimplicialFunctor.{u} (V n) PUnit.{v+1}) : x = y := by
  apply fun_ext (fun _ => Subsingleton.elim _ _)
  intro i j
  exact heq_of_eq (terminalIsTerminal.hom_ext _ _)

def pointTerminal : IsTerminal (CoherentNerve.{u} PUnit.{v+1}) := by
  letI (Y : SSet.{max u v}) : Unique (Y ⟶ CoherentNerve.{u} PUnit.{v+1}) := {
    default := {
      app d := ↾fun _ => constSimplex PUnit.unit d.unop
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro x
        exact point_unique _ _ }
    uniq f := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro x
      exact point_unique _ _ }
  exact IsTerminal.ofUnique _

open scoped SSet.modelCategoryQuillen in
lemma quasi (A : Type v) [S : SimplicialCategory.{u} A] (h : LocallyKan A) :
    IsQuasicategory (CoherentNerve A) := by
  apply (SSet.quasicategory_iff_of_isTerminal (CoherentNerveMap (collapse A)) pointTerminal).mpr
  apply inner
  intro a b
  have := h a b
  apply (kanFibration_iff_fibration _).mpr
  change HomotopicalAlgebra.Fibration (terminal.from (S.Hom a b))
  infer_instance
end

end Box

theorem coherentQuasicategory : Specs.JointFoundations.FND08.coherentQuasicategoryType.{u,v} := by
  intro A S h
  exact Box.quasi A h

theorem coherentInner : Specs.JointFoundations.FND08.coherentInnerType.{u,v} := by
  intro A B S T F _ _ h
  exact Box.inner F h

theorem coherentTrivial : Specs.JointFoundations.FND08.coherentTrivialType.{u,v} := by
  intro A B S T F _ _ hs hp n
  cases n with
  | zero => exact Box.zero_lift F hs
  | succ n =>
    refine Box.fill (n := ⦋n+1⦌) F _ (D := Set.univ) ?_ ⟨Set.mem_univ _,Set.mem_univ _⟩
      (by simp) (fun i j a b => liftsAllMonos _ (hp a b) _)
    intro m f
    change ¬ Function.Surjective f.toOrderHom ↔ _
    simp [Function.Surjective]

end JointFoundations.FND08
