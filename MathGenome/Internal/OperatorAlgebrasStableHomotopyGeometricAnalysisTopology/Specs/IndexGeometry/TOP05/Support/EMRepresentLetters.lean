import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresent

open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMLettersSpec
open EMRepresentSpec
universe u

def IsLetter {A : Type u} [AddCommGroup A] {n : ℕ} (a : A)
    (f : BasedMap (LinearizeSpec.S n) (K A n)) : Prop :=
  ∀ x, f x = symb A n x a

def exists_letter : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (n : ℕ) (a : A),
    ∃ f : BasedMap (LinearizeSpec.S n) (K A n), IsLetter a f

def cells : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (n : ℕ), Nonempty (Spaces.basedCells (K A n))

def detect : Prop :=
  ∀ (A C : Type u) [AddCommGroup A] [AddCommGroup C] (n : ℕ) (x y : H (K A n) C n),
    (∀ (a : A) (f : BasedMap (LinearizeSpec.S n) (K A n)), IsLetter a f →
      pullH f C n x = pullH f C n y) → x = y

end IndexGeometry.TOP05.EMLettersSpec
