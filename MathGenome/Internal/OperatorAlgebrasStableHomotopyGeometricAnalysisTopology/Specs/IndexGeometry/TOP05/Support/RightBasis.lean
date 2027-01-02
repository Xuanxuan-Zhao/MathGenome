import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Compactness
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical DirectSum
universe u
namespace IndexGeometry.TOP05.RightBasisSpec
open TheoriesSpec
section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C]
variable (E : C) [MonObj E]

/-- Write E-homology in the order X ∧ E by symmetry. For X = E this
places the right coefficient action on the second copy as in the cobar formula. -/
def extend {T X : C} (x : T ⟶ X ⊗ E) : T ⊗ E ⟶ X ⊗ E :=
  x ▷ E ≫ (α_ X E E).hom ≫ X ◁ MonObj.mul

def etaL : E ⟶ E ⊗ E := (ρ_ E).inv ≫ E ◁ MonObj.one
def etaR : E ⟶ E ⊗ E := (λ_ E).inv ≫ MonObj.one ▷ E

variable [Preadditive C] (S : ℤ → C)

def post {A B : C} (T : C) (f : A ⟶ B) : (T ⟶ A) →+ (T ⟶ B) where
  toFun a := a ≫ f
  map_zero' := zero_comp
  map_add' a b := Preadditive.add_comp _ _ _ _ _ _

/-- Graded coordinates, retaining the suspension on the coefficient object.
The (k,j) entry of the graded coefficient ring is [Sᵏ,Sʲ ∧ E].
Its right action is postcomposition with the right linear extension. -/
def Basis {I : Type u} {X : C} (d : I → ℤ) (b : ∀ i, S (d i) ⟶ X ⊗ E) : Prop :=
  ∀ n, Function.Bijective (DirectSum.toAddMonoid fun i => post (S n) (extend E (b i)))

/-- Degree n of the tensor product via its universal property. A pure
tensor pairs x of degree j with a class in πₙ(Σʲ(E ∧ Y)). Balancing moves
an entry [Sᵏ,Sʲ ∧ E] across the tensor sign by left multiplication on E ∧ Y. -/
def Balanced (X Y : C) (n : ℤ) {B : Type (u+1)} [AddCommGroup B]
    (p : ∀ j, (S j ⟶ X ⊗ E) → ((S n ⟶ (S j ⊗ E) ⊗ Y) →+ B)) : Prop :=
  (∀ j x x', p j (x+x') = p j x + p j x') ∧
  ∀ j k x (a : S k ⟶ S j ⊗ E) y,
    p k (a ≫ extend E x) y = p j x (y ≫ extend E a ▷ Y)

def external (X Y : C) (n j : ℤ) (x : S j ⟶ X ⊗ E) :=
  post (S n) (extend E x ▷ Y)

def Kunneth (X : C) : Prop :=
  (∀ Y n, Balanced E S X Y n (external E S X Y n) ∧
    ∀ (B : Type (u+1)) [AddCommGroup B] p, Balanced E S X Y n (B := B) p →
      ∃! h : (S n ⟶ (X ⊗ E) ⊗ Y) →+ B,
        ∀ j x y, h (external E S X Y n j x y) = p j x y) ∧
  ∀ (Z Y W : C) (f : X ⟶ Z) (g : Y ⟶ W) n j x y,
    external E S X Y n j x y ≫ ((f ▷ E) ⊗ₘ g) =
      external E S Z W n j (x ≫ f ▷ E) (y ≫ (S j ⊗ E) ◁ g)

def Comparison (X : C) : Prop :=
  ∀ {I : Type u} (d : I → ℤ) (b : ∀ i, S (d i) ⟶ X ⊗ E), Basis E S d b →
    Nonempty (IsColimit (Cofan.mk (X ⊗ E) (fun i => extend E (b i)))) ∧ Kunneth E S X
end

set_option maxHeartbeats 1000000 in
def result : Prop :=
  ∀ P : Presentation.{u}, letI := P.derived
    ∃ (_ : Preadditive Ho.{u}) (S : ℤ → Ho.{u})
      (e : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X),
      (∀ j X Y (f : X ⟶ Y) a, e j Y (a ≫ f) = (homotopy j).map f (e j X a)) ∧
      ∀ E : Ho.{u}, ∀ [MonObj E], (∀ X, Comparison E S X) ∧ Comparison E S E ∧
        etaL E ≫ MonObj.mul = 𝟙 E ∧ etaR E ≫ MonObj.mul = 𝟙 E
end IndexGeometry.TOP05.RightBasisSpec
