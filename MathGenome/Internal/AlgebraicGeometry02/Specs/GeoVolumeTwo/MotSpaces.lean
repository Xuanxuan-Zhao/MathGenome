import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.SetTheory.Cardinal.Regular

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot

abbrev Space := { X : SSet.{u} // X.KanComplex }
abbrev InfinityCategory := { X : SSet.{u} // X.Quasicategory }
abbrev Product (X Y : SSet.{u}) := X ⊗ Y
abbrev Mapping (X Y : SSet.{u}) := (ihom X).obj Y
abbrev FunctorMap (X Y : SSet.{u}) := X ⟶ Y
abbrev Transformation {X Y : SSet.{u}} (f g : X ⟶ Y) := SSet.Homotopy f g
abbrev Vertex (X : SSet.{u}) := X _⦋0⦌

variable {A B C D J : SSet.{u}}

def fiberProduct (f : A ⟶ C) (g : B ⟶ C) : SSet.{u} where
  obj n := { p : A.obj n × B.obj n // f.app n p.1 = g.app n p.2 }
  map {n m} a := ↾fun p => ⟨(A.map a p.val.1, B.map a p.val.2), by
    change f.app m (A.map a p.val.1) = g.app m (B.map a p.val.2)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, p.property]⟩
  map_id := by intros; ext p <;> simp
  map_comp := by intros; ext p <;> simp

def first (f : A ⟶ C) (g : B ⟶ C) : fiberProduct f g ⟶ A where
  app _ := ↾fun p => p.val.1
  naturality _ _ _ := rfl

def second (f : A ⟶ C) (g : B ⟶ C) : fiberProduct f g ⟶ B where
  app _ := ↾fun p => p.val.2
  naturality _ _ _ := rfl

def ends (f : A ⟶ C) (g : A ⟶ C) : A ⟶ C ⊗ C where
  app n := ↾fun p => (f.app n p, g.app n p)
  naturality := by intros; ext p; simp; rfl

def atVertex (n : ℕ) (i : Fin (n+1)) : 𝟙_ SSet.{u} ⟶ Δ[n] :=
  SSet.const (SSet.stdSimplex.const n i _)

def evalAt (X : SSet.{u}) (n : ℕ) (i : Fin (n+1)) :
    Mapping Δ[n] X ⟶ X :=
  (λ_ _).inv ≫ (atVertex n i ▷ _) ≫ MonoidalClosed.uncurry (𝟙 (Mapping Δ[n] X))

def paths (f g : A ⟶ C) :=
  fiberProduct (ends f g) (ends (evalAt C 1 0) (evalAt C 1 1))

def mappingSpace (x y : Vertex C) :=
  paths (SSet.const (X := 𝟙_ SSet) x) (SSet.const y)

/-- Representatives of πₙ, with the entire boundary fixed. -/
def sphereRep (n : ℕ) (x : Vertex C) :=
  { a : Δ[n] ⟶ C // (SSet.boundary n).ι ≫ a = SSet.const x }

def relHomotopic {n : ℕ} {x : Vertex C} (a b : sphereRep n x) : Prop :=
  ∃ H : Δ[n] ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ H = a.val ∧ SSet.ι₁ ≫ H = b.val ∧
    ((SSet.boundary n).ι ▷ Δ[1]) ≫ H = SSet.const x

def homotopyGroup (n : ℕ) (x : Vertex C) := Quot (@relHomotopic C n x)

def onRep (f : C ⟶ D) {n : ℕ} {x : Vertex C} (a : sphereRep n x) :
    sphereRep n (f.app _ x) :=
  ⟨a.val ≫ f, by rw [← Category.assoc, a.property, SSet.const_comp]⟩

def onGroup (f : C ⟶ D) (n : ℕ) (x : Vertex C) :
    homotopyGroup n x → homotopyGroup n (f.app _ x) :=
  Quot.map (onRep f) (by
    rintro a b ⟨H, h, k, e⟩
    exact ⟨H ≫ f, by rw [← Category.assoc, h]; rfl,
      by rw [← Category.assoc, k]; rfl, by rw [← Category.assoc, e, SSet.const_comp]⟩)

def WeakEquivalence (f : C ⟶ D) : Prop :=
  ∃ (X Y : Space.{u}) (i : C ⟶ X.val) (j : D ⟶ Y.val) (g : X.val ⟶ Y.val),
    SSet.anodyneExtensions i ∧ SSet.anodyneExtensions j ∧ i ≫ g = f ≫ j ∧
    Function.Bijective (SSet.mapπ₀ g) ∧
    ∀ (n : ℕ) (x : Vertex X.val), Function.Bijective (onGroup g (n+1) x)

open CartesianMonoidalCategory

def name (f : J ⟶ C) : 𝟙_ SSet ⟶ Mapping J C :=
  MonoidalClosed.curry ((ρ_ J).hom ≫ f)

def fixedDiagram (f : J ⟶ C) : C ⟶ Mapping J C :=
  toUnit _ ≫ name f

def diagonal (J C : SSet.{u}) : C ⟶ Mapping J C :=
  MonoidalClosed.curry (snd J C)

def cones (f : J ⟶ C) := paths (diagonal J C) (fixedDiagram f)
def cocones (f : J ⟶ C) := paths (fixedDiagram f) (diagonal J C)

def Contractible (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (a : (SSet.boundary n : SSet) ⟶ X), ∃ b : Δ[n] ⟶ X,
    (SSet.boundary n).ι ≫ b = a

def IsLimit (f : J ⟶ C) (c : Vertex (cones f)) : Prop :=
  ∀ d, Contractible (mappingSpace d c)

def IsColimit (f : J ⟶ C) (c : Vertex (cocones f)) : Prop :=
  ∀ d, Contractible (mappingSpace c d)

def apex (f : J ⟶ C) (c : Vertex (cocones f)) : Vertex C := c.val.1


/-- The 12 edge of the triangles used for postcomposition. -/
def legs (f : J ⟶ C) (c : Vertex (cocones f)) : J ⟶ Mapping Δ[1] C :=
  let h : Δ[1] ⟶ Mapping J C :=
    (ρ_ _).inv ≫ MonoidalClosed.uncurry (SSet.const (X := 𝟙_ SSet) c.val.2)
  MonoidalClosed.curry ((β_ _ _).hom ≫ MonoidalClosed.uncurry h)

def edgeRestriction (C : SSet.{u}) (i : Fin 3) : Mapping Δ[2] C ⟶ Mapping Δ[1] C :=
  (MonoidalClosed.pre (SSet.stdSimplex.map (SimplexCategory.δ i))).app C

/-- Total space of Map(x,f(-)), with a choice of composite along the cocone.
For each incoming edge, the space of triangle fillers is contractible. -/
def triangles (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) :=
  fiberProduct (lift (SSet.const x) (legs f c))
    (lift (evalAt C 2 0) (edgeRestriction C 0))

def compositeEdge (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) :
    triangles x f c ⟶ Mapping Δ[1] C :=
  second (lift (SSet.const x) (legs f c))
    (lift (evalAt C 2 0) (edgeRestriction C 0)) ≫ edgeRestriction C 1

def forgetEndpoints (x y : Vertex C) : mappingSpace x y ⟶ Mapping Δ[1] C :=
  second _ _

def PreservesAt (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) : Prop :=
  ∃ p : triangles x f c ⟶ mappingSpace x (apex f c),
    p ≫ forgetEndpoints _ _ = compositeEdge x f c ∧ WeakEquivalence p

def FilteredAt (κ : Cardinal.{v}) (J : SSet.{u}) : Prop :=
  J.Quasicategory ∧ ∀ (K : SSet.{u}),
    Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ →
    ∀ f : K ⟶ J, Nonempty (Vertex (cocones f))

def CompactAt (κ : Cardinal.{v}) (x : Vertex C) : Prop :=
  ∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J →
    ∀ (f : J ⟶ C) (c : Vertex (cocones f)), IsColimit f c → PreservesAt x f c

def Compact (x : Vertex C) := CompactAt (Cardinal.aleph0.{v}) x

def HasSmallColimits (C : SSet.{u}) : Prop :=
  ∀ (J : SSet.{u}), Small.{v} J.N → ∀ f : J ⟶ C, ∃ c, IsColimit f c

/-- Essential smallness of a mapping space, tested on its components
and pointed homotopy groups (the endpoint fiber is Kan in a quasicategory). -/
def SmallMapping (x y : Vertex C) : Prop :=
  Small.{v} (SSet.π₀ (mappingSpace x y)) ∧
    ∀ (n : ℕ) (p : Vertex (mappingSpace x y)), Small.{v} (homotopyGroup (n+1) p)

def AccessibleAt (κ : Cardinal.{v}) (C : SSet.{u}) : Prop :=
  C.Quasicategory ∧ κ.IsRegular ∧
  (∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J →
    ∀ f : J ⟶ C, ∃ c, IsColimit f c) ∧
  ∃ G : Set (Vertex C), Small.{v} G ∧
    (∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u,v} x y) ∧ (∀ x ∈ G, CompactAt κ x) ∧
    ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
      ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
        ∃ c, IsColimit f c ∧ apex f c = y

def Accessible (C : SSet.{u}) : Prop := ∃ κ : Cardinal.{v}, AccessibleAt κ C

def Presentable (C : SSet.{u}) : Prop :=
  Accessible.{u,v} C ∧ HasSmallColimits.{u,v} C

abbrev Index (n : SimplexCategory) := Fin (n.len+1)
abbrev Flag (n m : SimplexCategory) := Index m → Set (Index n)

def Admissible {n m : SimplexCategory} (i j : Index n) (s : Flag n m) : Prop :=
  Monotone s ∧ ∀ t, i ∈ s t ∧ j ∈ s t ∧ s t ⊆ Set.Icc i j

def imageFlag {n k m : SimplexCategory} (a : n ⟶ k) (s : Flag n m) : Flag k m :=
  fun t => a.toOrderHom '' s t

lemma admissible_image {n k m : SimplexCategory} (a : n ⟶ k) {s : Flag n m}
    {i j : Index n} (h : Admissible i j s) :
    Admissible (a.toOrderHom i) (a.toOrderHom j) (imageFlag a s) := by
  refine ⟨fun _ _ e => Set.image_mono (h.1 e), fun t =>
    ⟨Set.mem_image_of_mem _ (h.2 t).1, Set.mem_image_of_mem _ (h.2 t).2.1, ?_⟩⟩
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨a.toOrderHom.monotone ((h.2 t).2.2 hl).1, a.toOrderHom.monotone ((h.2 t).2.2 hl).2⟩

abbrev Family (m : SimplexCategory) (X Y : SSet.{u}) :=
  SSet.stdSimplex.obj m ⊗ X ⟶ Y

def run {m : SimplexCategory} (f : Family m A B) (x : A.obj (op m)) : B.obj (op m) :=
  f.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 m), x)

def CoreFamily {m : SimplexCategory} (f : Family m A B) : Prop :=
  ∀ (e : ⦋1⦌ ⟶ m) (x : Vertex A),
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
      (f.app _ (SSet.stdSimplex.objEquiv.symm e, A.σ 0 x))))

/-- A simplicial functor out of the coherent simplex. Its homs are nerves
of the posets of subsets containing both ends, with union for composition. -/
structure CoherentSimplex (P : SSet.{u} → Prop) (core : Bool) (n : SimplexCategory) where
  ob : Index n → { X // P X }
  act : ∀ (i j : Index n) (m : SimplexCategory) (s : Flag n m), Admissible i j s →
    Family m (ob i).val (ob j).val
  inv : ∀ i j m s h, core = true → CoreFamily (act i j m s h)
  natural : ∀ i j m s h (l : SimplexCategory) (a : l ⟶ m)
    (k : Admissible i j (s ∘ a.toOrderHom)),
    act i j l _ k = (SSet.stdSimplex.map a ▷ _) ≫ act i j m s h
  unit : ∀ i m s h, (∀ t, s t = {i}) → ∀ x, run (act i i m s h) x = x
  comp : ∀ i j k m s t r h g d, (∀ b, r b = s b ∪ t b) →
    ∀ x, run (act i k m r d) x = run (act j k m t g) (run (act i j m s h) x)

namespace CoherentSimplex
variable {P : SSet.{u} → Prop} {core : Bool} {n k l : SimplexCategory}

def restrict (a : n ⟶ k) (X : CoherentSimplex P core k) : CoherentSimplex P core n where
  ob i := X.ob (a.toOrderHom i)
  act _ _ _ s h := X.act _ _ _ (imageFlag a s) (admissible_image a h)
  inv _ _ _ _ h := X.inv _ _ _ _ (admissible_image a h)
  natural _ _ _ _ h _ b g := X.natural _ _ _ _ (admissible_image a h) _ b (admissible_image a g)
  unit _ _ _ h e := X.unit _ _ _ (admissible_image a h) (fun t => by
    simp [imageFlag, e t])
  comp _ _ _ _ _ _ _ h g d e :=
    X.comp _ _ _ _ _ _ _ (admissible_image a h) (admissible_image a g)
      (admissible_image a d) (fun b => by simp [imageFlag, e b, Set.image_union])

lemma ext_act {X Y : CoherentSimplex P core n} (e : X.ob = Y.ob)
    (h : HEq X.act Y.act) : X = Y := by
  cases X; cases Y; cases e; cases h; rfl

lemma restrict_id (X : CoherentSimplex P core n) : restrict (𝟙 n) X = X := by
  apply ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  have e : imageFlag (𝟙 n) s = s := by
    funext b
    exact Set.image_id _
  dsimp only [restrict]
  congr 1

lemma restrict_comp (a : n ⟶ k) (b : k ⟶ l) (X : CoherentSimplex P core l) :
    restrict (a ≫ b) X = restrict a (restrict b X) := by
  apply ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  have e : imageFlag (a ≫ b) s = imageFlag b (imageFlag a s) := by
    funext t
    exact (Set.image_image b.toOrderHom a.toOrderHom (s t)).symm
  dsimp only [restrict]
  congr 1
end CoherentSimplex

def coherentNerve (P : SSet.{u} → Prop) (core : Bool) : SSet.{u+1} where
  obj n := CoherentSimplex P core n.unop
  map a := ↾CoherentSimplex.restrict a.unop
  map_id := by intros; ext X; exact CoherentSimplex.restrict_id X
  map_comp := by intros; ext X; exact CoherentSimplex.restrict_comp _ _ X

def Spaces := coherentNerve SSet.KanComplex false
def Categories := coherentNerve SSet.Quasicategory true

structure PointedArity : Type u where
  size : ℕ

instance : Category.{0} PointedArity.{u} where
  Hom a b := Fin a.size → Option (Fin b.size)
  id _ := some
  comp f g i := (f i).bind g
  id_comp := by intros; rfl
  comp_id := by intros; funext i; simp
  assoc := by intros; funext i; simp [Option.bind_assoc]

def inert (n : ℕ) (i : Fin n) :
    (⟨n⟩ : PointedArity.{u}) ⟶ (⟨1⟩ : PointedArity.{u}) :=
  fun j => if j = i then some 0 else none

abbrev MonoidalDiagram := nerve PointedArity.{u+1} ⟶ Categories.{u}

def value (F : MonoidalDiagram.{u}) (n : ℕ) : SSet.{u} :=
  ((F.app _ (nerveEquiv.symm ⟨n⟩) : CoherentSimplex SSet.Quasicategory true ⦋0⦌).ob 0).val

def arrow (F : MonoidalDiagram.{u}) (n : ℕ) (i : Fin n) :
    CoherentSimplex SSet.Quasicategory true ⦋1⦌ :=
  F.app _ (nerve.edgeMk (inert n i)).edge


def underlying (X : Vertex Categories.{u}) : SSet.{u} :=
  (X.ob 0).val

def edgeFunctor (e : CoherentSimplex SSet.Quasicategory true ⦋1⦌) :
    (e.ob 0).val ⟶ (e.ob 1).val :=
  lift (SSet.const (SSet.stdSimplex.const 0 0 _)) (𝟙 _) ≫
    e.act 0 1 ⦋0⦌ (fun _ => Set.univ) (by
      refine ⟨monotone_const, fun t => ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩⟩
      intro x _
      exact ⟨Fin.zero_le _, Fin.le_last _⟩)

def projection (F : MonoidalDiagram.{u}) (n : ℕ) (i : Fin n) : value F n ⟶ value F 1 :=
  let e := (nerve.edgeMk (inert n i)).map F
  have s : ( (arrow F n i).ob 0).val = value F n := congrArg underlying e.src_eq
  have t : ( (arrow F n i).ob 1).val = value F 1 := congrArg underlying e.tgt_eq
  eqToHom s.symm ≫ edgeFunctor (arrow F n i) ≫ eqToHom t

def power (X : SSet.{u}) (n : ℕ) : SSet.{u} where
  obj m := Fin n → X.obj m
  map a := ↾fun x i => X.map a (x i)
  map_id := by intros; ext x i; simp
  map_comp := by intros; ext x i; simp

def segalMap (F : MonoidalDiagram.{u}) (n : ℕ) : value F n ⟶ power (value F 1) n where
  app m := ↾fun x i => (projection F n i).app m x
  naturality := by
    intro m k a
    ext x; funext i
    exact NatTrans.naturality_apply (projection F n i) a x

def Named (f : A ⟶ B) : Vertex (Mapping A B) := (name f).app _ PUnit.unit

def NaturallyEquivalent (f g : A ⟶ B) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk (Named f) ≅ SSet.HomotopyCategory.mk (Named g))

def CategoricalEquivalence (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A, NaturallyEquivalent (f ≫ g) (𝟙 A) ∧ NaturallyEquivalent (g ≫ f) (𝟙 B)

def SymmetricMonoidal := { F : MonoidalDiagram.{u} // ∀ n, CategoricalEquivalence (segalMap F n) }

def StrongSymmetricMonoidal (F G : SymmetricMonoidal.{u}) :=
  Transformation F.val G.val

end GeoVolumeTwo.Mot
namespace GeoVolumeTwo.Mot.Expected
def SpaceType := type_of% (@GeoVolumeTwo.Mot.Space.{u})
def InfinityCategoryType := type_of% (@GeoVolumeTwo.Mot.InfinityCategory.{u})
def ProductType := type_of% (@GeoVolumeTwo.Mot.Product.{u})
def MappingType := type_of% (@GeoVolumeTwo.Mot.Mapping.{u})
def FunctorMapType := type_of% (@GeoVolumeTwo.Mot.FunctorMap.{u})
def TransformationType := type_of% (@GeoVolumeTwo.Mot.Transformation.{u})
def mappingSpaceType := type_of% (@GeoVolumeTwo.Mot.mappingSpace.{u})
def homotopyGroupType := type_of% (@GeoVolumeTwo.Mot.homotopyGroup.{u})
def onGroupType := type_of% (@GeoVolumeTwo.Mot.onGroup.{u})
def WeakEquivalenceType := type_of% (@GeoVolumeTwo.Mot.WeakEquivalence.{u})
def conesType := type_of% (@GeoVolumeTwo.Mot.cones.{u})
def coconesType := type_of% (@GeoVolumeTwo.Mot.cocones.{u})
def IsLimitType := type_of% (@GeoVolumeTwo.Mot.IsLimit.{u})
def IsColimitType := type_of% (@GeoVolumeTwo.Mot.IsColimit.{u})
def PreservesAtType := type_of% (@GeoVolumeTwo.Mot.PreservesAt.{u})
def SpacesType := type_of% (@GeoVolumeTwo.Mot.Spaces.{u})
def CategoriesType := type_of% (@GeoVolumeTwo.Mot.Categories.{u})
def CategoricalEquivalenceType := type_of% (@GeoVolumeTwo.Mot.CategoricalEquivalence.{u})
def segalMapType := type_of% (@GeoVolumeTwo.Mot.segalMap.{u})
def SymmetricMonoidalType := type_of% (@GeoVolumeTwo.Mot.SymmetricMonoidal.{u})
def StrongSymmetricMonoidalType := type_of% (@GeoVolumeTwo.Mot.StrongSymmetricMonoidal.{u})
def FilteredAtType := type_of% (@GeoVolumeTwo.Mot.FilteredAt.{u,v})
def CompactAtType := type_of% (@GeoVolumeTwo.Mot.CompactAt.{u,v})
def CompactType := type_of% (@GeoVolumeTwo.Mot.Compact.{u,v})
def HasSmallColimitsType := type_of% (@GeoVolumeTwo.Mot.HasSmallColimits.{u,v})
def SmallMappingType := type_of% (@GeoVolumeTwo.Mot.SmallMapping.{u,v})
def AccessibleAtType := type_of% (@GeoVolumeTwo.Mot.AccessibleAt.{u,v})
def AccessibleType := type_of% (@GeoVolumeTwo.Mot.Accessible.{u,v})
def PresentableType := type_of% (@GeoVolumeTwo.Mot.Presentable.{u,v})
end GeoVolumeTwo.Mot.Expected
