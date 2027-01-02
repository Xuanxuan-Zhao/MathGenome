import Mathlib.SetTheory.Ordinal.Family
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberIntervalVanishing

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000


open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
variable {B : BU} {M : Realization B} {E : Exhaustion B} {S : H ≌ H}
def errors (z : ControlFamily M E S) (Q : Base B) {Z : H} (v : M.T Q ⟶ Z) :
    ∀ i : ℕ, (filtered M E Q ⋙ L ⋙ S.functor).obj ⟨i⟩ ⟶ Z :=
  fun i => z Q ⟨i⟩ ≫ M.arrow (inc E Q (TelescopeSpec.next ⟨i⟩)) ≫ v


namespace Interval
variable (M : Realization B) (E : Exhaustion B) [p : Preadditive H]
  (S : H ≌ H) (z : ControlFamily M E S) (P : Base B)
abbrev domain := filtered M E P ⋙ L ⋙ S.functor

end Interval
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval.Rank
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
variable [p : Preadditive H] {A C : Index ⥤ H} {Z W : H}
  (b : ∀ i : ℕ, A.obj ⟨i⟩ ⟶ Z)

def prev (i : ℕ) (y : A.obj ⟨i+1⟩ ⟶ Z) : A.obj ⟨i⟩ ⟶ Z :=
  b i + A.map (homOfLE (show (⟨i⟩ : Index) ≤ ⟨i+1⟩ from Nat.le_succ i)) ≫ y

/-- At each round keep precisely those values that can be continued
one step into every earlier round. A different lift is allowed for
each earlier round. -/
def viable (r : Ordinal.{1}) (i : ℕ) (x : A.obj ⟨i⟩ ⟶ Z) : Prop :=
  ∀ s : Ordinal.{1}, s < r → ∃ y, prev b i y = x ∧ viable s (i+1) y
termination_by r

variable {B : BU} {M : Realization B} {E : Exhaustion B} {S : H ≌ H}
  {z : ControlFamily M E S} {P Q : Base B}

abbrev baseErrors (z : ControlFamily M E S) (P : Base B) := errors z P (𝟙 _)

/-- The first round with a missing component anywhere among the connected
tests. All earlier rounds have witnesses at every stage of every test. -/
structure First (z : ControlFamily M E S) (P : Base B) (i : ℕ) (r : Ordinal.{1}) : Prop where
  connected : ConnectedTest P
  empty : ∀ x, ¬ viable (baseErrors z P) r i x
  earlier : ∀ s, s < r → ∀ Q : Base B, ConnectedTest Q → ∀ j,
    ∃ y, viable (baseErrors z Q) s j y


def obstructionSpec : Prop :=
  ∀ {B : BU} (M : Realization B) (w : M.Invariance) (E : Exhaustion B)
    [Preadditive H] (S : H ≌ H) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
    (z : ControlFamily M E S) (v : ∀ R : Base B, M.T R ⟶ M.T R),
    ControlTestsFor S z v → Extension.NaturalControl S z →
    ∀ (P : Base B) (i : ℕ) (r : Ordinal.{1}), First z P i r →
    ∃ (W : Base B → ℕ → H) (o : ∀ R j, W R j ⟶ M.T R),
      (∀ R j (Z : H) (t : M.T R ⟶ Z), o R j ≫ t = 0 ↔ ∃ x, viable (errors z R t) r j x) ∧
      (∀ R j, ∃ b, b ≫ M.arrow (inc E R ⟨j⟩) = o R j) ∧
      (∀ R j, ∃ b, b ≫ (v R - 𝟙 _) = o R j) ∧
      (∀ R j (X : H), CompactSpec.Compact X → ∀ x : X ⟶ W R j, x ≫ o R j = 0) ∧
      (∀ j, i ≤ j → o P j ≠ 0) ∧
      (∀ R Q (u : Over R Q) j, ∃ b, b ≫ o Q j = o R j ≫ M.arrow u)
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval.Rank
