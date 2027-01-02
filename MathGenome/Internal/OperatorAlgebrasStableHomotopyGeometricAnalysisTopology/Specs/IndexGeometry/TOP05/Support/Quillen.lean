import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableModel

open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.QuillenSpec
open LevelSpec OrthogonalSpec StableModelSpec Sequential
universe u

def cofibrant (X : Seq.{u}) : Prop :=
  ∃ A : Seq, Nonempty (IsInitial A) ∧ ∃ i : A ⟶ X, cof seq i

def pair (L : Seq.{u} ⥤ OrthogonalSpectrum.{u}) : Prop :=
  ∀ {X Y : Seq} (i : X ⟶ Y), cof seq i →
    cof orth (L.map i) ∧ (stableEquivalences i → stable restriction (L.map i))

def equivalence (L : Seq.{u} ⥤ OrthogonalSpectrum.{u}) (a : L ⊣ restriction) : Prop :=
  pair L ∧
  (∀ {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y),
    stable restriction f ↔ stableEquivalences (restriction.map f)) ∧
  ∀ (X : Seq), cofibrant X →
    stableEquivalences (a.unit.app X) ∧
    ∀ (Y : OrthogonalSpectrum) (f : L.obj X ⟶ Y),
      stable restriction f ↔ stableEquivalences (a.homEquiv X Y f)

def comparison : Prop :=
  ∃ (L : Seq.{u} ⥤ OrthogonalSpectrum.{u}) (a : L ⊣ restriction),
    (∀ X, (L.obj X).val = prolongation X) ∧
    (∀ X n x, HEq ((a.unit.app X).hom.level n x) (EnrichedSpec.eta X n x)) ∧
    (∀ X Y (T : CompHaus.{u}) (f : T → (L.obj X ⟶ Y)),
      EnrichedSpec.family T f ↔ EnrichedSpec.seqFamily T (fun t => a.homEquiv X Y (f t))) ∧
    equivalence L a

end IndexGeometry.TOP05.QuillenSpec
