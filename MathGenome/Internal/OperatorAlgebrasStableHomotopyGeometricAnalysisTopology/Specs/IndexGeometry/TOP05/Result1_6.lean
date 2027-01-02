import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Sequential
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.SequentialResult
open Sequential Spaces SpaceBridge

def groups : Prop :=
  ∀ (k : ℤ), (∀ n : ℕ, (2 ≤ (n : ℤ) + k ↔ tailStart k ≤ n)) ∧
    (∀ i : ℕ, ((tailStart k + i : ℕ) : ℤ) + k = (excessDegree k + i + 2 : ℕ)) ∧
    (∀ E : SequentialSpectrum.{u}, (stableGroupFunctor k).obj E =
      colimit (stableDiagram E k)) ∧
    (∀ (E F : SequentialSpectrum.{u}) (f : E ⟶ F),
      (stableGroupFunctor k).map f = colimMap (stablePiNatTrans f.hom k))

def shift : Prop :=
  ∀ (E : SequentialSpectrum.{u}) (k : ℤ),
    Nonempty (stableGroup (forwardLevelShift E) k ≅ stableGroup E (k - 1))

abbrev sphereUp (n : ℕ) : BasedSpace.{u} :=
  based (ULift.{u} (sphere n)) (ULift.up (sphere n).point)

def level (X : Objects.{u}) (n : ℕ) := (suspensionSpectrumOf X).obj.stage n

def cell (X : Objects.{u}) : (n : ℕ) → (Fin n → I) → X.val → level X n
  | 0, _, x => x
  | n+1, v, x => (suspensionSpectrumOf X).obj.structureMap n
      (suspMk _ (v 0) (cell X n (Fin.tail v) x))

/-- The cube parametrizes the sphere away from the pole. The formula
for cell inserts the new circle first, including at level zero. -/
def suspensionLevels : Prop :=
  ∀ n : ℕ, ∃ q : C((Fin n → I), sphereUp.{u} n),
    (∀ v, q v = (sphereUp n).point ↔ ∃ i, v i = 0 ∨ v i = 1) ∧
    (∀ v w, q v = q w → v = w ∨ q v = (sphereUp n).point) ∧
    (∀ z, z = (sphereUp n).point ∨ ∃ v, q v = z) ∧
    ∀ X : Objects.{u}, ∃ e : level X n ≃ₜ smash (sphereUp n) X.val,
      e (level X n).point = (smash (sphereUp n) X.val).point ∧
      ∀ v x, e (cell X n v x) = smashPoint (sphereUp n) X.val (q v) x

end IndexGeometry.TOP05.SequentialResult
