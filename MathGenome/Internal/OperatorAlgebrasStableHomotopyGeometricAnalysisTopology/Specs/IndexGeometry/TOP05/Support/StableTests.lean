import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LevelModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_7

open CategoryTheory
namespace IndexGeometry.TOP05.StableTestsSpec
open Sequential LevelSpec OrthogonalSpec
universe u

/-- Derived mapping classes in the level model structure. This formulation
works for arbitrary sources, including any cofibrant models. -/
def test {D : Type (u+1)} [Category.{u} D] (E : Levels D)
    (U : D ⥤ Seq.{u}) {X Y : D} (f : X ⟶ Y) : Prop :=
  ∀ Z : D, isOmegaSpectrum (U.obj Z) →
    Function.Bijective (fun g : (weak E).Q.obj Y ⟶ (weak E).Q.obj Z =>
      (weak E).Q.map f ≫ g)

def detection {D : Type (u+1)} [Category.{u} D] (E : Levels D)
    (U : D ⥤ Seq.{u}) : Prop :=
  ∀ {X Y : D} (f : X ⟶ Y), stableEquivalences (U.map f) ↔ test E U f

def sequential : Prop := detection seq.{u} (𝟭 _)
def orthogonal : Prop := detection orth.{u} restriction

def replacement : Prop :=
  ∃ Q : OrthogonalSpectrum.{u} ⥤ OrthogonalSpectrum.{u}, ∃ η : 𝟭 _ ⟶ Q,
    ∀ X, isOmegaSpectrum (restriction.obj (Q.obj X)) ∧
      stableEquivalences (restriction.map (η.app X))

end IndexGeometry.TOP05.StableTestsSpec
