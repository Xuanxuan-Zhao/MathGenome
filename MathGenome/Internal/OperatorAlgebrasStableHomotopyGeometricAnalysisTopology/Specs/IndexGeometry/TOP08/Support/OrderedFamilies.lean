import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

noncomputable section
open CategoryTheory HomotopicalAlgebra Opposite SSet
open scoped Simplicial
namespace IndexGeometry.TOP08.Ordered
open SSet.modelCategoryQuillen
set_option backward.isDefEq.respectTransparency false
abbrev C := SimplexCategoryᵒᵖ
abbrev O := Ordinal.{0}
abbrev Base := SSet.{1}

structure Data (X : Base) where
  size : ∀ i, X.obj i → O
  act : ∀ {i j : C}, (i ⟶ j) → X.obj i → O → O

variable {X Y Z : Base}

def Data.pull (D : Data X) (f : Y ⟶ X) : Data Y where
  size i y := D.size i (f.app i y)
  act g y := D.act g (f.app _ y)

structure Laws (D : Data X) : Prop where
  bound : ∀ {i j} (g : i ⟶ j) x a, a < D.size i x → D.act g x a < D.size j (X.map g x)
  outside : ∀ {i j} (g : i ⟶ j) x a, ¬ a < D.size i x → D.act g x a = 0
  unit : ∀ i x a, a < D.size i x → D.act (𝟙 i) x a = a
  comp : ∀ {i j k} (g : i ⟶ j) (h : j ⟶ k) x a, a < D.size i x →
    D.act (g ≫ h) x a = D.act h (X.map g x) (D.act g x a)

structure SectionOf (D : Data X) (f : Y ⟶ X) where
  val : ∀ i, Y.obj i → O
  bound : ∀ i y, val i y < D.size i (f.app i y)
  nat : ∀ {i j} (g : i ⟶ j) y, val j (Y.map g y) = D.act g (f.app i y) (val i y)

def Kan (D : Data X) : Prop :=
  ∀ (n : ℕ) (i : Fin (n+2)) (b : Δ[n+1] ⟶ X)
    (s : SectionOf D (Λ[n+1,i].ι ≫ b)), ∃ t : SectionOf D b,
      ∀ j y, t.val j (Λ[n+1,i].ι.app j y) = s.val j y

def Sphere (r : ℕ) : Base :=
  TopCat.toSSet.obj (TopCat.of (ULift.{1} (TOP05.Spaces.sphere (r-1)).space))

def SameType (A B : Base) : Prop :=
  ∃ (f : A ⟶ B) (g : B ⟶ A), Nonempty (SSet.Homotopy (f ≫ g) (𝟙 A)) ∧
    Nonempty (SSet.Homotopy (g ≫ f) (𝟙 B))


def point (i : C) : (Δ[0] : Base).obj i :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

def atPoint (D : Data (Δ[0] : Base)) (h : Laws D) : Base where
  obj i := Set.Iio (D.size i (point i))
  map {i j} g := ↾fun a => ⟨D.act g (point i) a.val, h.bound g _ _ a.property⟩
  map_id i := by ext a; exact h.unit i _ _ a.property
  map_comp g k := by ext a; exact h.comp g k _ _ a.property

abbrev Rank := { r : ℕ // 3 ≤ r }

structure Good (r : Rank) (D : Data X) : Prop where
  localLaw : ∀ (n : SimplexCategory) (b : stdSimplex.obj n ⟶ X), Laws (D.pull b)
  localKan : ∀ (n : SimplexCategory) (b : stdSimplex.obj n ⟶ X), Kan (D.pull b)
  sphere : ∀ b : Δ[0] ⟶ X, SameType (atPoint (D.pull b) (localLaw _ b)) (Sphere r)

abbrev Family (r : Rank) (X : Base) := { D : Data X // Good r D }

variable {r : Rank}

def pull (D : Family r X) (f : Y ⟶ X) : Family r Y :=
  ⟨D.val.pull f, funGood⟩
where
  funGood : Good r (D.val.pull f) :=
    ⟨fun n b => D.property.localLaw n (b ≫ f), fun n b => D.property.localKan n (b ≫ f),
     fun b => D.property.sphere (b ≫ f)⟩

def BG (r : Rank) : Base where
  obj i := Family r (stdSimplex.obj i.unop)
  map g := ↾fun D => pull D (SSet.stdSimplex.map g.unop)
  map_id i := by
    apply ConcreteCategory.hom_ext; intro D
    change pull D (SSet.stdSimplex.map (𝟙 i.unop)) = D
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {i j k} g h := by
    apply ConcreteCategory.hom_ext; intro D
    change pull D (SSet.stdSimplex.map (h.unop ≫ g.unop)) = _
    rw [Functor.map_comp]
    rfl

def Classifies : Prop :=
  ∀ r : Rank, ∃ U : Family r (BG r), ∀ (X : Base) (D : Family r X),
    ∃! f : X ⟶ BG r, pull U f = D

def Global : Prop :=
  ∀ (r : Rank) (X : Base) (D : Family r X), Laws D.val ∧ Kan D.val

def UniqueOrder : Prop :=
  ∀ (A B : Type) (s : A → A → Prop) (t : B → B → Prop)
    [IsWellOrder A s] [IsWellOrder B t], Subsingleton (s ≃r t)

def Prisms : Prop :=
  ∀ (E X : Base) (p : E ⟶ X), Fibration p →
    (∀ (Y : Base) (A : Y.Subcomplex) (i : Fin 2),
      HasLiftingProperty (A.unionProd Λ[1,i]).ι p) ∧
    (∀ (n : ℕ) (i : Fin (n+2)),
      HasLiftingProperty (Subcomplex.unionProd Λ[n+1,i] ∂Δ[1]).ι p)

/-- Coordinates for independently well-ordered sets of lifts. -/
structure Presentation (X : Base) where
  lifts : ∀ i, X.obj i → Type
  lt : ∀ i x, lifts i x → lifts i x → Prop
  wo : ∀ i x, IsWellOrder _ (lt i x)
  restrict : ∀ {i j} (g : i ⟶ j) x, lifts i x → lifts j (X.map g x)

def Coordinates (P : Presentation X) (D : Data X) :=
  { e : ∀ i x, (P.lt i x) ≃r ((· < ·) : Set.Iio (D.size i x) → _ → Prop) //
    ∀ {i j} (g : i ⟶ j) x a,
      (e j _ (P.restrict g x a)).val = D.act g x (e i x a).val }

def Normalize : Prop :=
  ∀ (X : Base) (P : Presentation X), ∃! D : Data X,
    (∀ {i j} (g : i ⟶ j) x a, ¬ a < D.size i x → D.act g x a = 0) ∧
    Nonempty (Coordinates P D)

def Projection : Prop :=
  ∀ (r : Rank) (X : Base) (D : Family r X),
    ∃ (E : Base) (p : E ⟶ X), Fibration p ∧
      ∃ e : ∀ i, E.obj i ≃ (Σ x, Set.Iio (D.val.size i x)),
        (∀ i a, p.app i a = (e i a).1) ∧
        ∀ {i j} (g : i ⟶ j) a, (e j (E.map g a)).2.val =
          D.val.act g (e i a).1 (e i a).2.val
abbrev BGType := Rank → Base
