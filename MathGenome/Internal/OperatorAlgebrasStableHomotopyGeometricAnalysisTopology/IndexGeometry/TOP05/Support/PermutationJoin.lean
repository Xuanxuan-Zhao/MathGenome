import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationJoin
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace IndexGeometry.TOP05.PermutationUnit.Unions.SingularTests
open PermutationSpec
universe u

namespace RelativePath

variable {X T Y : SimSpec.{u}} (p : PermutationSpec.Hom T Y)
  (a b : PermutationSpec.Hom X T)

lemma pointEq {A B : SSet.{u}} {f g : A ⟶ B} (e : f = g) (q) (x : A.obj q) :
    f.app q x = g.app q x := by subst g; rfl

lemma res {A B : SSet.{u}} (h : A ⟶ B) {q r : Deg} (g : q ⟶ r) (x : A.obj q) :
    h.app r (A.map g x) = B.map g (h.app q x) :=
  ConcreteCategory.congr_hom (h.naturality g) x

lemma iter (A : SSet.{u}) {q r t : Deg} (f : q ⟶ r) (g : r ⟶ t) (x : A.obj q) :
    A.map (f ≫ g) x = A.map g (A.map f x) :=
  ConcreteCategory.congr_hom (A.map_comp f g) x

lemma same (A : SSet.{u}) {q : Deg} (x : A.obj q) : A.map (𝟙 q) x = x :=
  ConcreteCategory.congr_hom (A.map_id q) x

/-- A simplex together with a path over its image in Y. The path is evaluated
    on every restriction, so it records the entire simplicial prism. -/
structure Cell (n : ℕ) (q : Deg) where
  x : (X.level n).obj.obj q
  path : ∀ {r : Deg}, (q ⟶ r) → Edge r → (T.level n).obj.obj r
  nat : ∀ {r t : Deg} (f : q ⟶ r) (g : r ⟶ t) s,
    (T.level n).obj.map g (path f s) = path (f ≫ g) ((Δ[1] : SSet.{0}).map g s)
  left : ∀ {r} (f : q ⟶ r), path f (vertexEdge r 0) =
    (a.app n).app r ((X.level n).obj.map f x)
  right : ∀ {r} (f : q ⟶ r), path f (vertexEdge r 1) =
    (b.app n).app r ((X.level n).obj.map f x)
  over : ∀ {r} (f : q ⟶ r) s, (p.app n).app r (path f s) =
    (p.app n).app r ((a.app n).app r ((X.level n).obj.map f x))

variable {p a b} {n m l : ℕ} {q r t : Deg}

lemma cell_ext {z w : Cell p a b n q} (h : z.x = w.x)
    (e : ∀ {r} (f : q ⟶ r) s, z.path f s = w.path f s) : z = w := by
  cases z; cases w; congr
  funext r f s
  exact e f s

def restrict (g : q ⟶ r) (z : Cell p a b n q) : Cell p a b n r where
  x := (X.level n).obj.map g z.x
  path f s := z.path (g ≫ f) s
  nat f h s := by rw [z.nat, Category.assoc]
  left f := by rw [z.left, iter]
  right f := by rw [z.right, iter]
  over f s := by rw [z.over, iter]

variable (p a b) in
abbrev level (n : ℕ) : Based.{u} where
  obj := {
    obj := Cell p a b n
    map := fun g => TypeCat.ofHom (restrict g)
    map_id := by
      intro q
      ext z
      exact cell_ext (same _ z.x) (by intros; simp [restrict])
    map_comp := by
      intro q r t g h
      ext z
      exact cell_ext (iter _ g h z.x) (by intros; simp [restrict]) }
  pt q := {
    x := (X.level n).pt q
    path := fun {r} _ _ => (T.level n).pt r
    nat := fun _ g _ => (T.level n).nat g
    left := by intro r f; rw [(X.level n).nat, a.pt]
    right := by intro r f; rw [(X.level n).nat, b.pt]
    over := by intro r f s; rw [(X.level n).nat, a.pt] }
  nat := fun g => cell_ext ((X.level n).nat g) (fun _ _ => rfl)

def action (i : PermutationSpec.Arrow q m n) (z : Cell p a b m q) : Cell p a b n q where
  x := X.act i z.x
  path f s := T.act (pull f i) (z.path f s)
  nat := by
    intro r t f g s
    rw [T.nat, z.nat]
    congr 1
    apply Subtype.ext
    ext v
    change i.val ((v.map g.unop).map f.unop) = i.val (v.map (f ≫ g).unop)
    rw [← Convexity.StdSimplex.map_comp]
    rfl
  left f := by rw [z.left, X.nat, a.nat]
  right f := by rw [z.right, X.nat, b.nat]
  over f s := by rw [p.nat, z.over, X.nat, a.nat, p.nat]

variable (p a b)

abbrev spectrum : SimSpec.{u} where
  level := level p a b
  act := fun i z => action i z
  nat := by
    intro q r m n g i z
    apply cell_ext (X.nat g i z.x)
    intro t f s
    change T.act (pull (g ≫ f) i) _ = T.act (pull f (pull g i)) _
    congr 1
    apply Subtype.ext
    ext v
    change i.val (v.map (g ≫ f).unop) = i.val ((v.map f.unop).map g.unop)
    rw [← Convexity.StdSimplex.map_comp]
    rfl
  zero := by
    intro q m n z
    exact cell_ext (X.zero (n := n) z.x) (fun f s => T.zero (n := n) (z.path f s))
  base := by
    intro q m n i
    exact cell_ext (X.base i) (fun f _ => T.base (pull f i))
  ident := by
    intro q n z
    exact cell_ext (X.ident z.x) (fun f s => T.ident (z.path f s))
  comp := by
    intro q l m n i j k h z
    exact cell_ext (X.comp i j k h z.x) (fun f s =>
      T.comp (pull f i) (pull f j) (pull f k) (fun v => h (v.map f.unop)) (z.path f s))

def proj : PermutationSpec.Hom (spectrum p a b) X where
  app n := { app := fun _ => TypeCat.ofHom Cell.x, naturality := by intros; rfl }
  pt := by intros; rfl
  nat := by intros; rfl

abbrev strip (B : SSet.{u}) : SSet.{u} where
  obj q := B.obj q × Edge q
  map g := TypeCat.ofHom (Prod.map (B.map g) ((Δ[1] : SSet.{0}).map g))
  map_id := by intro q; ext x <;> simp
  map_comp := by intros; ext x <;> simp

lemma distinct (q : Deg) : vertexEdge q 0 ≠ vertexEdge q 1 := by
  intro h
  have e := SSet.stdSimplex.objEquiv.symm.injective h
  have : (0 : Fin 2) = 1 := congrArg (fun f : q.unop ⟶ ⦋1⦌ => f.toOrderHom 0) e
  contradiction

section
variable {B E F : SSet.{u}} (A : B.Subcomplex) (u v : B ⟶ E)
  (H : ∀ q, A.toSSet.obj q → Edge q → E.obj q)

def prescribed (q : Deg) (x : B.obj q) (s : Edge q) (y : E.obj q) : Prop :=
  (s = vertexEdge q 0 ∧ y = u.app q x) ∨
  (s = vertexEdge q 1 ∧ y = v.app q x) ∨
  ∃ h : x ∈ A.obj q, y = H q ⟨x,h⟩ s

/-- Glue the boundary homotopy and the two endpoint maps by their graph.
    The domain of this single-valued graph is a subcomplex of the strip. -/
lemma extend (d : E ⟶ F) (hd : ∀ k, HasLiftingProperty ∂Δ[k].ι d)
    (eq : u ≫ d = v ≫ d)
    (hn : ∀ {q r} (g : q ⟶ r) x s, E.map g (H q x s) =
      H r (A.toSSet.map g x) ((Δ[1] : SSet.{0}).map g s))
    (hl : ∀ q x, H q x (vertexEdge q 0) = u.app q x.val)
    (hr : ∀ q x, H q x (vertexEdge q 1) = v.app q x.val)
    (ho : ∀ q x s, d.app q (H q x s) = d.app q (u.app q x.val)) :
    ∃ L : strip B ⟶ E,
      (∀ q x s y, prescribed A u v H q x s y → L.app q (x,s) = y) ∧
      ∀ q x s, d.app q (L.app q (x,s)) = d.app q (u.app q x) := by
  have uniq : ∀ q x s y z, prescribed A u v H q x s y →
      prescribed A u v H q x s z → y = z := by
    intro q x s y z hy hz
    rcases hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨h,rfl⟩
    · rcases hz with ⟨_,rfl⟩ | ⟨e,_⟩ | ⟨k,rfl⟩
      · rfl
      · exact (distinct q e).elim
      · exact (hl q ⟨x,k⟩).symm
    · rcases hz with ⟨e,_⟩ | ⟨_,rfl⟩ | ⟨k,rfl⟩
      · exact (distinct q e.symm).elim
      · rfl
      · exact (hr q ⟨x,k⟩).symm
    · rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨k,rfl⟩
      · exact hl q ⟨x,h⟩
      · exact hr q ⟨x,h⟩
      · rfl
  have stable : ∀ {q r} (g : q ⟶ r) x s y, prescribed A u v H q x s y →
      prescribed A u v H r (B.map g x) ((Δ[1] : SSet.{0}).map g s) (E.map g y) := by
    intro q r g x s y h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨k,rfl⟩
    · exact .inl ⟨rfl,(res u g x).symm⟩
    · exact .inr (.inl ⟨rfl,(res v g x).symm⟩)
    · exact .inr (.inr ⟨A.map g k,hn g ⟨x,k⟩ s⟩)
  let S : (strip B).Subcomplex := {
    obj := fun q z => ∃ y, prescribed A u v H q z.1 z.2 y
    map := by
      intro q r g z h
      obtain ⟨y,hy⟩ := h
      exact ⟨_,stable g z.1 z.2 y hy⟩ }
  let w : S.toSSet ⟶ E := {
    app := fun _ => TypeCat.ofHom fun z => Classical.choose z.property
    naturality := by
      intro q r g
      ext z
      exact uniq r _ _ _ _ (Classical.choose_spec (S.toSSet.map g z).property)
        (stable g _ _ _ (Classical.choose_spec z.property)) }
  let fst : strip B ⟶ B := { app := fun _ => TypeCat.ofHom Prod.fst, naturality := by intros; rfl }
  have sq : CommSq w S.ι d (fst ≫ u ≫ d) := by
    constructor
    ext q z
    change d.app q (w.app q z) = d.app q (u.app q z.val.1)
    have hw : prescribed A u v H q z.val.1 z.val.2 (w.app q z) :=
      Classical.choose_spec z.property
    rcases hw with ⟨_,e⟩ | ⟨_,e⟩ | ⟨k,e⟩
    · rw [e]
    · rw [e]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app eq.symm q) z.val.1
    · rw [e]
      exact ho q ⟨_,k⟩ _
  have all : (MorphismProperty.monomorphisms SSet.{u}).rlp d := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨k⟩
    exact hd k
  have : HasLiftingProperty S.ι d := all _ inferInstance
  refine ⟨sq.lift, ?_, fun q x s => pointEq sq.fac_right q (x,s)⟩
  intro q x s y hy
  let z : S.toSSet.obj q := ⟨(x,s), y, hy⟩
  exact (pointEq sq.fac_left q z).trans
    (uniq q x s _ y (Classical.choose_spec z.property) hy)
end

variable {p a b}

def read (z : Cell p a b n q) (s : Edge q) := z.path (𝟙 q) s

lemma read_nat (g : q ⟶ r) (z : Cell p a b n q) (s : Edge q) :
    (T.level n).obj.map g (read z s) =
      read (restrict g z) ((Δ[1] : SSet.{0}).map g s) := by
  simp only [read, restrict, z.nat, Category.id_comp, Category.comp_id]

lemma read_left (z : Cell p a b n q) :
    read z (vertexEdge q 0) = (a.app n).app q z.x := by
  rw [read, z.left, same]

lemma read_right (z : Cell p a b n q) :
    read z (vertexEdge q 1) = (b.app n).app q z.x := by
  rw [read, z.right, same]

lemma read_over (z : Cell p a b n q) (s : Edge q) :
    (p.app n).app q (read z s) = (p.app n).app q ((a.app n).app q z.x) := by
  rw [read, z.over, same]

/-- Extend the path data over the strip, then evaluate on restrictions to
    reconstruct a lift into the relative path spectrum. -/
lemma liftLevel (hp : ∀ k, HasLiftingProperty ∂Δ[k].ι (p.app n))
    (e : a.app n ≫ p.app n = b.app n ≫ p.app n)
    {B : SSet.{u}} (A : B.Subcomplex) :
    HasLiftingProperty A.ι ((proj p a b).app n) := by
  constructor
  intro h g sq
  have hx (q) (z : A.toSSet.obj q) :
      (show Cell p a b n q from h.app q z).x = g.app q z.val :=
    pointEq sq.w q z
  let H := fun q (z : A.toSSet.obj q) s => read (show Cell p a b n q from h.app q z) s
  obtain ⟨L,hL,hP⟩ := extend A (g ≫ a.app n) (g ≫ b.app n) H (p.app n) hp
    (by rw [Category.assoc, Category.assoc, e])
    (by
      intro q r f z s
      dsimp only [H]
      rw [read_nat, res h f z]
      rfl)
    (by intro q z; dsimp only [H]; rw [read_left, hx]; rfl)
    (by intro q z; dsimp only [H]; rw [read_right, hx]; rfl)
    (by intro q z s; dsimp only [H]; rw [read_over, hx]; rfl)
  let liftCell : ∀ q, B.obj q → Cell p a b n q := fun q z => {
    x := g.app q z
    path := fun {r} f s => L.app r (B.map f z,s)
    nat := by
      intro r t f k s
      rw [iter]
      exact (res L k (B.map f z,s)).symm
    left := by
      intro r f
      rw [← res g f]
      exact hL r _ _ _ (.inl ⟨rfl,rfl⟩)
    right := by
      intro r f
      rw [← res g f]
      exact hL r _ _ _ (.inr (.inl ⟨rfl,rfl⟩))
    over := by
      intro r f s
      rw [← res g f]
      exact hP r _ s }
  let l : B ⟶ (level p a b n).obj := {
    app := fun q => TypeCat.ofHom (liftCell q)
    naturality := by
      intro q r f
      ext z
      apply cell_ext (res g f z)
      intro t k s
      change L.app t (B.map k (B.map f z),s) = L.app t (B.map (f ≫ k) z,s)
      rw [iter] }
  refine ⟨⟨⟨l, ?_, rfl⟩⟩⟩
  ext q z
  apply cell_ext (hx q z).symm
  intro r f s
  change L.app r (B.map f z.val,s) = (show Cell p a b n q from h.app q z).path f s
  refine (hL r (B.map f z.val) s (H r (A.toSSet.map f z) s)
    (.inr (.inr ⟨A.map f z.property,rfl⟩))).trans ?_
  dsimp only [H]
  rw [res h f z]
  change (show Cell p a b n q from h.app q z).path (f ≫ 𝟙 r) s = _
  rw [Category.comp_id]

lemma read_act (i : PermutationSpec.Arrow q m n) (z : Cell p a b m q) (s : Edge q) :
    read (action i z) s = T.act i (read z s) := by
  change T.act (pull (𝟙 q) i) _ = _
  have e : pull (𝟙 q) i = i := by
    apply Subtype.ext
    ext v
    change i.val (v.map id) = i.val v
    rw [Convexity.StdSimplex.map_id]
  rw [e]
  rfl

lemma fromSection (l : PermutationSpec.Hom X (spectrum p a b))
    (e : (show X ⟶ spectrum p a b from l) ≫ proj p a b = 𝟙 X) : Nonempty (Cylinder a b) := by
  have hx (n q) (x : (X.level n).obj.obj q) :
      (show Cell p a b n q from (l.app n).app q x).x = x :=
    pointEq (congrArg (fun k : PermutationSpec.Hom X X => k.app n) e) q x
  refine ⟨{
    run := fun n q x s => read (show Cell p a b n q from (l.app n).app q x) s
    nat := ?_
    base := ?_
    act := ?_
    start := ?_
    finish := ?_ }⟩
  · intro n q r g x s
    rw [read_nat, res (l.app n) g x]
    rfl
  · intro n q s
    rw [l.pt]
    rfl
  · intro q m n i x s
    rw [l.nat]
    exact read_act i _ s
  · intro n q x
    rw [read_left, hx]
  · intro n q x
    rw [read_right, hx]

end RelativePath

/-- Cofibrancy supplies a section of the relative path projection. -/
theorem joinTrivial : joinsOverTrivial.{u} := by
  intro X T Y hx p hp a b e
  have h : PermutationSpec.trivial (RelativePath.proj p a b) := by
    intro n k
    exact RelativePath.liftLevel (hp n)
      (congrArg (fun f : PermutationSpec.Hom X Y => f.app n) e) ∂Δ[k]
  obtain ⟨l,hl⟩ := hx _ h (𝟙 X)
  exact RelativePath.fromSection l hl

end IndexGeometry.TOP05.PermutationUnit.Unions.SingularTests
