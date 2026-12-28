import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Homotopy.HomotopyGroup

/-! FND-08, Simplicial nerves. All simplicial sets in a diagram are
taken in a common universe. Tensor denotes the pointwise cartesian product. -/
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08
universe u

def SimplexOrderType := ∀ (n : ℕ), SimplexCategory

abbrev SimplexOrder (n : ℕ) : SimplexCategory :=
  ⦋n⦌

def SimplicialSetsType := Type (u + 1)

abbrev SimplicialSets  : Type (u + 1) :=
  SSet.{u}

def StandardSimplexType := ∀ (n : ℕ), SSet.{u}

abbrev StandardSimplex (n : ℕ) : SSet.{u} :=
  Δ[n]

def BoundaryInclusionType := ∀ (n : ℕ), (∂Δ[n] : SSet.{u}) ⟶ Δ[n]

abbrev BoundaryInclusion (n : ℕ) : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  ∂Δ[n].ι

def HornInclusionType := ∀ (n : ℕ) (i : Fin (n + 1)), (Λ[n, i] : SSet.{u}) ⟶ Δ[n]

abbrev HornInclusion (n : ℕ) (i : Fin (n + 1)) : (Λ[n, i] : SSet.{u}) ⟶ Δ[n] :=
  Λ[n, i].ι

def IsQuasicategoryType := ∀ (X : SSet.{u}), Prop

abbrev IsQuasicategory (X : SSet.{u}) : Prop :=
  SSet.Quasicategory X

def IsKanComplexType := ∀ (X : SSet.{u}), Prop

abbrev IsKanComplex (X : SSet.{u}) : Prop :=
  SSet.KanComplex X

def LiftsAgainstType := ∀ {A B X Y : SSet.{u}} (j : A ⟶ B) (p : X ⟶ Y), Prop

abbrev LiftsAgainst {A B X Y : SSet.{u}} (j : A ⟶ B) (p : X ⟶ Y) : Prop :=
  HasLiftingProperty j p

def IsInnerFibrationType := ∀ {X Y : SSet.{u}} (f : X ⟶ Y), Prop

abbrev IsInnerFibration {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  SSet.InnerFibration f

def IsRightFibrationType := ∀ {X Y : SSet.{u}} (f : X ⟶ Y), Prop

abbrev IsRightFibration {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → 
    HasLiftingProperty (HornInclusion (n + 1) i) f

def IsLeftFibrationType := ∀ {X Y : SSet.{u}} (f : X ⟶ Y), Prop

abbrev IsLeftFibration {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) → 
    HasLiftingProperty (HornInclusion (n + 1) i) f

def IsKanFibrationType := ∀ {X Y : SSet.{u}} (f : X ⟶ Y), Prop

abbrev IsKanFibration {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 
    HasLiftingProperty (HornInclusion (n + 1) i) f

def IsTrivialKanFibrationType := ∀ {X Y : SSet.{u}} (f : X ⟶ Y), Prop

abbrev IsTrivialKanFibration {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n : ℕ, HasLiftingProperty (BoundaryInclusion n) f

def SimplicialExponentialType := ∀ (A Y : SSet.{u}), SSet.{u}

abbrev SimplicialExponential (A Y : SSet.{u}) : SSet.{u} :=
  (SSet.stdSimplex ⋙ tensorLeft A).op ⋙ yoneda.obj Y

def VertexComponentsType := ∀ (X : SSet.{u}), Type u

abbrev VertexComponents (X : SSet.{u}) : Type u :=
  SSet.π₀ X

def SameComponentType := ∀ {X : SSet.{u}} (x y : X _⦋0⦌), Prop

abbrev SameComponent {X : SSet.{u}} (x y : X _⦋0⦌) : Prop :=
  Relation.EqvGen SSet.π₀Rel x y

def SimpliciallyHomotopicType := ∀ {X Y : SSet.{u}} (f g : X ⟶ Y), Prop

abbrev SimpliciallyHomotopic {X Y : SSet.{u}} (f g : X ⟶ Y) : Prop :=
  Relation.EqvGen (fun a b : X ⟶ Y => Nonempty (SSet.Homotopy a b)) f g

def ElementaryHomotopyRelType := ∀ {X Y : SSet.{u}} (A : X.Subcomplex) (f g : X ⟶ Y), Prop

abbrev ElementaryHomotopyRel {X Y : SSet.{u}} (A : X.Subcomplex) (f g : X ⟶ Y) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ∧
    A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ f

def SimpliciallyHomotopicRelType := ∀ {X Y : SSet.{u}} (A : X.Subcomplex) (f g : X ⟶ Y), Prop

abbrev SimpliciallyHomotopicRel {X Y : SSet.{u}} (A : X.Subcomplex) (f g : X ⟶ Y) : Prop :=
  Relation.EqvGen (ElementaryHomotopyRel A) f g

def SimplicialHomotopyEquivalenceType := ∀ {X Y : SSet.{u}} (f : X ⟶ Y), Prop

abbrev SimplicialHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, SimpliciallyHomotopic (f ≫ g) (𝟙 X) ∧ SimpliciallyHomotopic (g ≫ f) (𝟙 Y)

def RealizationType := SSet.{u} ⥤ TopCat.{u}

abbrev Realization  : SSet.{u} ⥤ TopCat.{u} :=
  SSet.toTop

def SingularType := TopCat.{u} ⥤ SSet.{u}

abbrev Singular  : TopCat.{u} ⥤ SSet.{u} :=
  TopCat.toSSet

def MapBasedCubeType := ∀ {X Y : TopCat.{u}} (p : X ⟶ Y) (n : ℕ) (x : X) (a : GenLoop (Fin n) X x), GenLoop (Fin n) Y (p x)

abbrev MapBasedCube {X Y : TopCat.{u}} (p : X ⟶ Y) (n : ℕ) (x : X) (a : GenLoop (Fin n) X x) : GenLoop (Fin n) Y (p x) :=
  ⟨p.hom.comp a.1, fun t ht => congrArg p (a.2 t ht)⟩

-- Specify the induced isomorphisms on every representative of the quotients.
-- Using successors tests precisely the positive homotopy groups.
def TopologicalWeakEquivalenceType := ∀ {X Y : TopCat.{u}} (p : X ⟶ Y), Prop

abbrev TopologicalWeakEquivalence {X Y : TopCat.{u}} (p : X ⟶ Y) : Prop :=
  (∃ e : ZerothHomotopy X ≃ ZerothHomotopy Y,
    ∀ x : X, e (.mk x) = .mk (p x)) ∧
  ∀ (n : ℕ) (x : X), ∃ e : HomotopyGroup (Fin (n + 1)) X x ≃*
      HomotopyGroup (Fin (n + 1)) Y (p x),
    ∀ a : GenLoop (Fin (n + 1)) X x, e ⟦a⟧ = ⟦MapBasedCube p (n + 1) x a⟧

def WeakHomotopyEquivalenceType := ∀ {X Y : SSet.{u}} (f : X ⟶ Y), Prop

abbrev WeakHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  TopologicalWeakEquivalence (Realization.map f)

end Specs.JointFoundations.FND08
