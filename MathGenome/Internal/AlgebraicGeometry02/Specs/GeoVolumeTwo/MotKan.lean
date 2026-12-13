import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory MonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Kan

variable {E S : SSet.{u}}

/-- Trivial fibrations in the lifting presentation of simplicial sets. -/
def Trivial (p : E ⟶ S) : Prop :=
  (MorphismProperty.monomorphisms SSet).rlp p

def BoundaryTest (p : E ⟶ S) : Prop :=
  ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p

/-- On a fibration model, a boundary extension over the specified
simplex up to a homotopy fixed over its boundary. -/
def WeakTest (p : E ⟶ S) : Prop :=
  ∀ (n : ℕ) (a : (SSet.boundary n : SSet) ⟶ E) (b : Δ[n] ⟶ S),
    a ≫ p = (SSet.boundary n).ι ≫ b →
    ∃ (d : Δ[n] ⟶ E) (H : Δ[n] ⊗ Δ[1] ⟶ S),
      (SSet.boundary n).ι ≫ d = a ∧ SSet.ι₀ ≫ H = d ≫ p ∧ SSet.ι₁ ≫ H = b ∧
      ((SSet.boundary n).ι ▷ Δ[1]) ≫ H =
        CartesianMonoidalCategory.fst _ _ ≫ a ≫ p

def Fibers (p : E ⟶ S) : Prop :=
  ∀ y : Vertex S, Contractible (fiberProduct p (SSet.const (X := 𝟙_ SSet) y))

/-- A square includes a specified homotopy on the boundary. A solution
extends the top map and extends this homotopy with the bottom map fixed. -/
def HomotopyTest (f : E ⟶ S) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ E) (b : Δ[n] ⟶ S)
    (H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ S),
    SSet.ι₀ ≫ H = a ≫ f → SSet.ι₁ ≫ H = ∂Δ[n].ι ≫ b →
    ∃ (d : Δ[n] ⟶ E) (K : Δ[n] ⊗ Δ[1] ⟶ S),
      ∂Δ[n].ι ≫ d = a ∧ SSet.ι₀ ≫ K = d ≫ f ∧ SSet.ι₁ ≫ K = b ∧
      (∂Δ[n].ι ▷ Δ[1]) ≫ K = H

namespace Expected

def restriction : Prop :=
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) (p : E ⟶ S) [Mono i] [Fibration p]
    (q : MonoidalClosed.internalHom.PullbackObjObj i p),
    Fibration q.π ∧ (SSet.anodyneExtensions i ∨ Trivial p → Trivial q.π)

def replacement : Prop :=
  ∃ (R : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 _ ⟶ R),
    ∀ X, SSet.anodyneExtensions (η.app X) ∧ (R.obj X).KanComplex ∧
      WeakEquivalence (η.app X)

def factorization : Prop :=
  MorphismProperty.HasFunctorialFactorization SSet.anodyneExtensions
    (fibrations SSet.{u})

def boundary : Prop :=
  ∀ {E S : SSet.{u}} (p : E ⟶ S), BoundaryTest p ↔ Trivial p

def fibers : Prop :=
  ∀ {E S : SSet.{u}} (p : E ⟶ S) [Fibration p],
    (WeakTest p ↔ BoundaryTest p) ∧ (BoundaryTest p ↔ Fibers p)

def equivalence : Prop :=
  ∀ {E S : SSet.{u}} [E.KanComplex] [S.KanComplex] (p : E ⟶ S),
    Trivial p ↔ Fibration p ∧ WeakEquivalence p

def homotopyFibers : Prop :=
  ∀ {X E S : SSet.{u}} [X.KanComplex] [S.KanComplex]
    (i : X ⟶ E) (p : E ⟶ S) [Fibration p], SSet.anodyneExtensions i →
    (WeakTest p ↔ Fibers p) ∧ (Fibers p ↔ WeakEquivalence (i ≫ p))

def homotopyTest : Prop :=
  ∀ {X S : SSet.{u}} [X.KanComplex] [S.KanComplex] (f : X ⟶ S),
    HomotopyTest f ↔ WeakEquivalence f

end Expected
end GeoVolumeTwo.Mot.Kan
