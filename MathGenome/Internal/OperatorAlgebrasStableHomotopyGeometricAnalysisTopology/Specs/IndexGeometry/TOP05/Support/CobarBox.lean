import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerSpheres

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.CobarBoxSpec
open TheoriesSpec AdamsSpec TowerSpec TowerRealizationSpec OrthogonalSpec Sequential
open ConvolutionSpec OrthogonalComparison
universe u
set_option maxHeartbeats 1600000

abbrev Q (P : Presentation.{u}) := restriction ⋙ seq P
abbrev suspQ (P : Presentation.{u}) := restriction ⋙ suspensionFunctor ⋙ seq P

def boundary (P : Presentation.{u}) {A B C : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C}
    (c : Collapse i q) : (Q P).obj C ⟶ (suspQ P).obj A :=
  haveI : IsIso (localizeSpectrum.map c.c) := stableEquivalences.Q_inverts c.c c.iso
  haveI : IsIso ((seq P).map c.c) := inferInstanceAs (IsIso (P.comparison.functor.map (localizeSpectrum.map c.c)))
  inv ((seq P).map c.c) ≫ (seq P).map (convenientBoundary (restriction.map i))

def naturalType : Prop :=
  ∀ (P : Presentation.{u}) {A B C A' B' C' : Sp.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} (a : Collapse f g) (a' : Collapse f' g')
    {x : A ⟶ A'} {y : B ⟶ B'} {z : C ⟶ C'}
    (s : f ≫ y = x ≫ f') (r : g ≫ z = y ≫ g'),
    (Q P).map z ≫ boundary P a' = boundary P a ≫ (suspQ P).map x

def boxType : Prop :=
  ∀ (P : Presentation.{u}) [Preadditive Ho.{u}]
    {A B C X Y Z D E F W : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C} {j : X ⟶ Y} {p : Y ⟶ Z}
    {k : D ⟶ E} {r : E ⟶ F} (o : Collapse k r) (w : D ⟶ W)
    (ha : letI := P.model; SmashSpec.cofiber i q)
    (hb : letI := P.model; SmashSpec.cofiber j p) (hw : cofObj P W),
    letI := P.strict
    ∀ (f : B ⊗ Y ⟶ E) (g : C ⊗ Z ⟶ F) (a : A ⊗ Y ⟶ D) (b : B ⊗ X ⟶ D)
      (l : A ⊗ Z ⟶ W) (s : C ⊗ X ⟶ W),
      i ▷ Y ≫ f = a ≫ k → B ◁ j ≫ f = b ≫ k →
      (q ⊗ₘ p) ≫ g = f ≫ r → i ▷ X ≫ b = A ◁ j ≫ a →
      A ◁ p ≫ l = a ≫ w → q ▷ X ≫ s = b ≫ w →
      ∃ (c : Collapse (i ▷ Z) (q ▷ Z)) (c' : Collapse (C ◁ j) (C ◁ p)),
        (Q P).map g ≫ boundary P o ≫ (suspQ P).map w =
          (boundary P c ≫ (suspQ P).map l) + (boundary P c' ≫ (suspQ P).map s)

end IndexGeometry.TOP05.CobarBoxSpec
