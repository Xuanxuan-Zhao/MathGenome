import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.PinchedModel

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Wide
open HC
universe u v
variable {n m d e k : SimplexCategory}

/-- Store top indices in reverse order so both cuts are maxima. -/
@[ext] structure Flag (n d : SimplexCategory) where
  low : PQ.Flag n d
  high : PQ.Flag n d
  chain : ∀ i j p q, p ∈ low.sets i → q ∈ high.sets j → p ≤ q.rev

variable (x y : Flag n d)
def normal : Flag n d :=
  ⟨PQ.normal x.low, PQ.normal x.high, fun i j p q h l => x.chain i j p q h.1 l.1⟩

def Rel : Prop := PQ.mk.{0} x.low = PQ.mk y.low ∧ PQ.mk.{0} x.high = PQ.mk y.high

def pull (f : e ⟶ d) : Flag n e :=
  ⟨PQ.pull x.low f, PQ.pull x.high f, fun _ _ => x.chain _ _⟩

def revMap (f : n ⟶ m) : n ⟶ m :=
  SimplexCategory.Hom.mk ⟨fun i => (f.toOrderHom i.rev).rev,
    fun _ _ h => Fin.rev_le_rev.mpr (f.toOrderHom.monotone (Fin.rev_le_rev.mpr h))⟩

def push (f : n ⟶ m) : Flag m d where
  low := PQ.push x.low f
  high := PQ.push x.high (revMap f)
  chain := by
    rintro i j _ _ ⟨p,h,rfl⟩ ⟨q,l,rfl⟩
    change f.toOrderHom p ≤ (f.toOrderHom q.rev).rev.rev
    rw [Fin.rev_rev]
    exact f.toOrderHom.monotone (x.chain i j p q h l)

abbrev Cell (n d : SimplexCategory) := ULift.{u} (Quot (@Rel n d))
def mk : Cell.{u} n d := ⟨Quot.mk _ x⟩

def objW (n : SimplexCategory) : SSet.{u} where
  obj d := Cell n d.unop
  map f := ↾fun z => ULift.up (Quot.lift (fun w => Quot.mk Rel (pull w f.unop)) (by
    intro a b h
    exact Quot.sound ⟨congrArg ((PQ.objQ n).map f) h.1,congrArg ((PQ.objQ n).map f) h.2⟩) z.down)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    exact Quot.inductionOn z (fun _ => rfl)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    exact Quot.inductionOn z (fun _ => rfl)

def W : SimplexCategory ⥤ SSet.{u} where
  obj := objW
  map f := {
    app i := ↾fun z => ULift.up (Quot.lift (fun w => Quot.mk Rel (push w f)) (by
      intro a b h
      exact Quot.sound ⟨congrArg ((PQ.Q.map f).app i) h.1,
        congrArg ((PQ.Q.map (revMap f)).app i) h.2⟩) z.down)
    naturality _ _ _ := by
      apply ConcreteCategory.hom_ext
      rintro ⟨z⟩
      exact Quot.inductionOn z (fun _ => rfl) }
  map_id n := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    refine Quot.inductionOn z ?_
    intro a
    change mk (push a (𝟙 n)) = mk a
    have h : revMap (𝟙 n) = 𝟙 n := by ext j : 3; exact Fin.rev_rev j
    apply congrArg mk
    apply Flag.ext
    · exact PQ.Flag.ext (funext fun j => Set.image_id _)
    · change PQ.push _ (revMap _) = _
      rw [h]
      exact PQ.Flag.ext (funext fun j => Set.image_id _)
  map_comp f g := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    refine Quot.inductionOn z ?_
    intro a
    change mk (push a (f ≫ g)) = mk (push (push a f) g)
    have h : revMap (f ≫ g) = revMap f ≫ revMap g := by
      ext j : 3
      exact congrArg (fun t => (g.toOrderHom t).rev) (Fin.rev_rev _).symm
    apply congrArg mk
    apply Flag.ext
    · exact PQ.Flag.ext (funext fun j => (Set.image_image g.toOrderHom f.toOrderHom _).symm)
    · change PQ.push _ (revMap (f ≫ g)) = _
      rw [h]
      exact PQ.Flag.ext (funext fun j =>
        (Set.image_image (revMap g).toOrderHom (revMap f).toOrderHom _).symm)

def pinch : W.{u} ⟶ PQ.Q where
  app n := {
    app _ := ↾fun z => Quot.lift (fun a => PQ.mk a.low) (by
      intro a b h
      exact congrArg ULift.up (congrArg ULift.down h.1)) z.down
    naturality _ _ _ := by
      apply ConcreteCategory.hom_ext
      rintro ⟨z⟩
      exact Quot.inductionOn z (fun _ => rfl) }
  naturality _ _ _ := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    exact Quot.inductionOn z (fun _ => rfl)

def WType := SimplexCategory ⥤ SSet.{u}
def pinchType := W.{u} ⟶ PQ.Q
def Canonical : Prop := ∀ {n d} (a b : Flag n d), mk.{u} a = mk b ↔ normal a = normal b

def Supported (I : Set (V n)) : Prop :=
  (∀ i, x.low.sets i ⊆ I) ∧ ∀ i, x.high.sets i ⊆ Fin.rev ⁻¹' I

def Face (I : Set (V n)) (z : Cell.{u} n d) : Prop :=
  ∃ a : Flag n d, mk a = z ∧ Supported a I

def Faces : Prop :=
  (∀ {m n : SimplexCategory} (f : m ⟶ n), Function.Injective f.toOrderHom →
    Mono (W.{u}.map f) ∧ ∀ d (z : Cell.{u} n d),
      z ∈ Set.range ((W.map f).app (op d)) ↔ Face (Set.range f.toOrderHom) z) ∧
  (∀ {n d} (I : Set (V n)) (a : Flag n d),
    Face I (mk.{u} a) ↔ Supported (normal a) I) ∧
  ∀ {n d} (I J : Set (V n)) (z : Cell.{u} n d),
    Face (I ∩ J) z ↔ Face I z ∧ Face J z

abbrev Path (i j : V k) (d : SimplexCategory) := (hom.{u} i j).obj (op d)

variable {i j : V k} (c : V k →o V n) (r : V k →o Fin 2)

def trace (hi : r i = 0) (hj : r j = 1) (w : Path.{u} i j d) : Flag n d where
  low := {
    sets t := c '' {p | p ∈ (w.obj t).down.val ∧ r p = 0}
    mono := by
      intro s t h
      have l := leOfHom (w.map (homOfLE h))
      exact Set.image_mono fun p hp => ⟨l hp.1,hp.2⟩
    ne := ⟨_,i,⟨(w.obj 0).down.property.1,hi⟩,rfl⟩ }
  high := {
    sets t := (fun p => (c p).rev) '' {p | p ∈ (w.obj t).down.val ∧ r p = 1}
    mono := by
      intro s t h
      have l := leOfHom (w.map (homOfLE h))
      exact Set.image_mono fun p hp => ⟨l hp.1,hp.2⟩
    ne := ⟨_,j,⟨(w.obj 0).down.property.2.1,hj⟩,rfl⟩ }
  chain := by
    rintro s t _ _ ⟨p,⟨_,hp⟩,rfl⟩ ⟨q,⟨_,hq⟩,rfl⟩
    rw [Fin.rev_rev]
    apply c.monotone
    exact le_of_not_gt fun h => by have := r.monotone h.le; omega

variable {A : Type v} [S : SimplicialCategory.{u} A] {a b : A}
abbrev M (a b : A) := WideMap (PQ.vertex a) (PQ.vertex b)

def dataOf (z : (M a b).obj (op n)) (c : V k →o V n) (r : V k →o Fin 2) :
    SimplicialFunctor (V k) A :=
  z.val.app (op k) (stdSimplex.objMk c,stdSimplex.objMk r)

def Matches (z : (M a b).obj (op n)) (g : W.obj n ⟶ S.Hom a b) : Prop :=
  ∀ {k} (c : V k →o V n) (r : V k →o Fin 2) {i j : V k}
    (hi : r i = 0) (hj : r j = 1) {d} (w : Path.{u} i j d),
    HEq (((dataOf z c r).map i j).app (op d) w)
      (g.app (op d) (mk (trace c r hi hj w)))

def Identification : Prop :=
  ∀ (A : Type v) [S : SimplicialCategory.{u} A] (a b : A),
    ∃ E : ∀ n, (M a b).obj (op n) ≃ (W.obj n ⟶ S.Hom a b),
      (∀ n z g, E n z = g ↔ Matches z g) ∧
      ∀ {m n} (f : m ⟶ n) z, E m ((M a b).map f.op z) = W.map f ≫ E n z

def Functorial : Prop :=
  ∀ {A B : Type v} [S : SimplicialCategory.{u} A] [U : SimplicialCategory.{u} B]
    (F : SimplicialFunctor A B) {a b : A} {n : SimplexCategory}
    (z : (M a b).obj (op n)) (g : W.obj n ⟶ S.Hom a b), Matches z g →
    ∃ w : (M (F.obj a) (F.obj b)).obj (op n),
      w.val = z.val ≫ CoherentNerveMap F ∧ Matches w (g ≫ F.map a b)

def Comparison : Prop :=
  ∀ {A : Type v} [S : SimplicialCategory.{u} A] {a b : A} {n : SimplexCategory}
    (z : (PQ.R a b).obj (op n)) (g : PQ.Q.obj n ⟶ S.Hom a b), PQ.Matches z g →
    Matches ((RightPinch (PQ.vertex a) (PQ.vertex b)).app (op n) z) (pinch.app n ≫ g)

end Specs.JointFoundations.FND08.Wide
