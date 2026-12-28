import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Coherent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Slices

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.PQ
open HC Blocks
universe u v
variable {n m d e : SimplexCategory}

@[ext] structure Flag (n d : SimplexCategory) where
  sets : V d → Set (V n)
  mono : Monotone sets
  ne : (sets 0).Nonempty

variable (x y : Flag n d)

lemma first (i : V d) : x.sets 0 ⊆ x.sets i := x.mono (Fin.zero_le _)

def peak (i : V d) : V n :=
  (Set.exists_max_image (x.sets i) id (Set.toFinite _) (x.ne.mono (first x i))).choose

lemma greatest (i : V d) : IsGreatest (x.sets i) (peak x i) := by
  have h := (Set.exists_max_image (x.sets i) id (Set.toFinite _) (x.ne.mono (first x i))).choose_spec
  exact ⟨h.1, fun {a} ha => h.2 a ha⟩

def Rel : Prop := ∃ r ∈ x.sets 0, r ∈ y.sets 0 ∧
  ∀ i j, r ≤ j → (j ∈ x.sets i ↔ j ∈ y.sets i)

def normal : Flag n d where
  sets i := x.sets i ∩ Set.Ici (peak x 0)
  mono _ _ h := Set.inter_subset_inter (x.mono h) (Set.Subset.refl _)
  ne := ⟨_, (greatest x 0).1, by simp⟩

def pull (f : e ⟶ d) : Flag n e where
  sets i := x.sets (f.toOrderHom i)
  mono := x.mono.comp f.toOrderHom.monotone
  ne := x.ne.mono (first x _)

def push (f : n ⟶ m) : Flag m d where
  sets i := f.toOrderHom '' x.sets i
  mono _ _ h := Set.image_mono (x.mono h)
  ne := x.ne.image _

lemma relPush (f : n ⟶ m) (h : Rel x y) : Rel (push x f) (push y f) := by
  obtain ⟨r,hx,hy,H⟩ := h
  refine ⟨_, Set.mem_image_of_mem f.toOrderHom hx, Set.mem_image_of_mem _ hy, ?_⟩
  intro i j hj
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases le_total r a with l|l
    · exact ⟨a,(H i a l).mp ha,rfl⟩
    · exact ⟨r, first y i hy, le_antisymm hj (f.toOrderHom.monotone l)⟩
  · rintro ⟨a,ha,rfl⟩
    rcases le_total r a with l|l
    · exact ⟨a,(H i a l).mpr ha,rfl⟩
    · exact ⟨r, first x i hx, le_antisymm hj (f.toOrderHom.monotone l)⟩

abbrev Cell (n d : SimplexCategory) := ULift.{u} (Quot (@Rel n d))
def mk : Cell.{u} n d := ⟨Quot.mk _ x⟩

def objQ (n : SimplexCategory) : SSet.{u} where
  obj d := Cell n d.unop
  map f := ↾fun z => ULift.up (Quot.lift (fun w => Quot.mk Rel (pull w f.unop)) (by
    rintro a b ⟨r,ha,hb,H⟩
    exact Quot.sound ⟨r,first a _ ha,first b _ hb,fun i => H _⟩) z.down)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    exact Quot.inductionOn z (fun _ => rfl)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    exact Quot.inductionOn z (fun _ => rfl)

def Q : SimplexCategory ⥤ SSet.{u} where
  obj := objQ
  map f := {
    app _ := ↾fun z => ULift.up (Quot.lift (fun w => Quot.mk Rel (push w f))
      (fun a b h => Quot.sound (relPush a b f h)) z.down)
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
    exact congrArg mk (Flag.ext (funext fun j => Set.image_id _))
  map_comp f g := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    refine Quot.inductionOn z ?_
    intro a
    change mk (push a (f ≫ g)) = mk (push (push a f) g)
    exact congrArg mk (Flag.ext (funext fun j => (Set.image_image g.toOrderHom f.toOrderHom (a.sets j)).symm))

lemma peak_eq (h : Rel x y) (i : V d) : peak x i = peak y i := by
  obtain ⟨r,hx,hy,H⟩ := h
  exact le_antisymm
    ((greatest y i).2 ((H i _ ((greatest x i).2 (first x i hx))).mp (greatest x i).1))
    ((greatest x i).2 ((H i _ ((greatest y i).2 (first y i hy))).mpr (greatest y i).1))

def proj : Q.{u} ⟶ stdSimplex where
  app n := {
    app _ := ↾fun z => Quot.lift (fun a => stdSimplex.objMk
      ⟨peak a, fun i j h => (greatest a j).2 (a.mono h (greatest a i).1)⟩)
      (by
        intro a b h
        apply stdSimplex.objEquiv.injective
        ext i : 3
        exact peak_eq a b h i) z.down
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext
      rintro ⟨z⟩
      exact Quot.inductionOn z (fun _ => rfl) }
  naturality n m f := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext
    rintro ⟨z⟩
    refine Quot.inductionOn z ?_
    intro a
    apply stdSimplex.objEquiv.injective
    ext j : 3
    change peak (push a f) j = f.toOrderHom (peak a j)
    apply (greatest (push a f) j).unique
    refine ⟨Set.mem_image_of_mem _ (greatest a j).1, ?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact f.toOrderHom.monotone ((greatest a j).2 hb)

def QType := SimplexCategory ⥤ SSet.{u}
def projType := Q.{u} ⟶ stdSimplex

def Canonical : Prop := ∀ {n d} (x y : Flag n d),
  mk.{u} x = mk y ↔ normal x = normal y

def Face (I : Set (V n)) (z : Cell.{u} n d) : Prop :=
  ∃ a : Flag n d, mk a = z ∧ ∀ i, a.sets i ⊆ I

def Faces : Prop :=
  (∀ {m n : SimplexCategory} (f : m ⟶ n), Function.Injective f.toOrderHom →
    Mono (Q.{u}.map f) ∧ ∀ d (z : Cell.{u} n d),
      z ∈ Set.range ((Q.map f).app (op d)) ↔ Face (Set.range f.toOrderHom) z) ∧
  (∀ {n d} (I : Set (V n)) (a : Flag n d),
    Face I (mk.{u} a) ↔ ∀ i, (normal a).sets i ⊆ I) ∧
  ∀ {n d} (I J : Set (V n)) (z : Cell.{u} n d),
    Face (I ∩ J) z ↔ Face I z ∧ Face J z

def mix (t : V d →o Fin 2) : Flag n d where
  sets i := {j | j ∈ x.sets i ∨ (t i = 1 ∧ j = ⊤)}
  mono := by
    rintro i k h j (hj|⟨ht,rfl⟩)
    · exact Or.inl (x.mono h hj)
    · have := t.monotone h
      exact Or.inr ⟨by omega,rfl⟩
  ne := x.ne.mono fun _ h => Or.inl h

def apex (n d : SimplexCategory) : Flag n d :=
  ⟨fun _ => {⊤}, monotone_const, Set.singleton_nonempty _⟩

def Contraction : Prop := ∀ n, ∃ H : Q.{u}.obj n ⊗ Δ[1] ⟶ Q.obj n,
  ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = SSet.const (Y := Q.obj n) (mk (apex n ⦋0⦌)) ∧
  ∀ {d} (a : Flag n d) (t : V d →o Fin 2),
    H.app (op d) (mk a, stdSimplex.objMk t) = mk (mix a t)

variable {A : Type v} [S : SimplicialCategory.{u} A]

def unit (a : A) (d : SimplexCategoryᵒᵖ) : (S.Hom a a).obj d :=
  (S.id a).app d PUnit.unit

lemma unit_comp (a b : A) (d : SimplexCategoryᵒᵖ) (z : (S.Hom a b).obj d) :
    (S.comp a a b).app d (z,unit a d) = z :=
  ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f d) (S.right_unit a b)) z

def constant (a : A) (n : SimplexCategory) : SimplicialFunctor (V n) A where
  obj _ := a
  map _ _ := {
    app d := ↾fun _ => unit a d
    naturality i j f := by
      apply ConcreteCategory.hom_ext; intro z
      exact (S.id a).naturality_apply f PUnit.unit }
  map_id _ := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    rfl
  map_comp _ _ _ := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    exact (unit_comp a a d (unit a d)).symm

abbrev vertex (a : A) : (CoherentNerve A) _⦋0⦌ := constant a ⦋0⦌
abbrev R (a b : A) := MapR (vertex a) (vertex b)
abbrev L (n : SimplexCategory) := (left n ⦋0⦌).toOrderHom
abbrev T (n : SimplexCategory) := (right n ⦋0⦌).toOrderHom 0
abbrev Cross (i : V n) := hom.{u} (L n i) (T n)

def strip (i : V n) (w : (Cross.{u} i).obj (op d)) : Flag n d where
  sets j := L n ⁻¹' (w.obj j).down.val
  mono _ _ h := by
    have H := leOfHom (w.map (homOfLE h))
    exact fun _ ha => H ha
  ne := ⟨i,(w.obj 0).down.property.1⟩

def dataOf {a b : A} (z : (R a b).obj (op n)) :
    SimplicialFunctor (V (cat n ⦋0⦌)) A := SSet.yonedaEquiv z.val

def Matches {a b : A} (z : (R a b).obj (op n)) (g : Q.obj n ⟶ S.Hom a b) : Prop :=
  ∀ (i : V n) (d : SimplexCategory) (w : (Cross.{u} i).obj (op d)),
    HEq (((dataOf z).map (L n i) (T n)).app (op d) w)
      (g.app (op d) (mk (strip i w)))

def Identification : Prop :=
  ∀ (A : Type v) [S : SimplicialCategory.{u} A] (a b : A),
    ∃ E : ∀ n, (R a b).obj (op n) ≃ (Q.obj n ⟶ S.Hom a b),
      (∀ n z g, E n z = g ↔ Matches z g) ∧
      ∀ {m n} (f : m ⟶ n) z, E m ((R a b).map f.op z) = Q.map f ≫ E n z

def Functorial : Prop :=
  ∀ {A B : Type v} [S : SimplicialCategory.{u} A] [U : SimplicialCategory.{u} B]
    (F : SimplicialFunctor A B) {a b : A} {n : SimplexCategory}
    (z : (R a b).obj (op n)) (g : Q.obj n ⟶ S.Hom a b), Matches z g →
    ∃ w : (R (F.obj a) (F.obj b)).obj (op n),
      w.val = z.val ≫ CoherentNerveMap F ∧ Matches w (g ≫ F.map a b)

end Specs.JointFoundations.FND08.PQ
