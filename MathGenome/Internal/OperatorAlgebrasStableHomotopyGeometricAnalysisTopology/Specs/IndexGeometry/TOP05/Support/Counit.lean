import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresent

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.CounitSpec
open EMRepresentSpec
universe u

/-- The derived counit, evaluated on the based CW approximation Kₙ of ΩKₙ₊₁. -/
def range : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A))
    (n : ℕ), 1 ≤ n →
    Nonempty (Spaces.basedCells (K A n)) ∧
    P202Specs.Topology.IsWeakHomotopyEquivalence (adjoint (sigma A h n)).hom ∧
    (∀ x (t : I), sigma A h n (suspMk (K A n) t x) =
      asPath (adjoint (sigma A h n) x) t) ∧
    ∀ (B : Type u) [AddCommGroup B] (i : ℕ),
      (i ≤ 2*n → Function.Bijective (pullH (sigma A h n) B i)) ∧
      (i ≤ 2*n+1 → Function.Injective (pullH (sigma A h n) B i))

abbrev Operation (A : Type u) [AddCommGroup A] :=
  ∀ (n : ℕ) (X : BasedSpace.{u}), H X A n → H X A (n+1)

def Stable {A : Type u} [AddCommGroup A] (T : Operation A) : Prop :=
  (∀ (n : ℕ) (X Y : BasedSpace.{u}), Nonempty (Spaces.basedCells X) →
    Nonempty (Spaces.basedCells Y) → ∀ (f : BasedMap X Y) (x : H Y A n),
      pullH f A (n+1) (T n Y x) = T n X (pullH f A n x)) ∧
  ∀ (n : ℕ) (X : BasedSpace.{u}), Nonempty (Spaces.basedCells X) →
    ∀ (x : H X A n) (y : H (suspension X) A (n+1)), Suspended x y →
      Suspended (T n X x) (T (n+1) (suspension X) y)

def detection : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (ι : Family.{u}), Represents ι → SuspensionLaw ι →
    ∀ T U : Operation A, Stable T → Stable U →
    T 1 (K A 1) (ι A 1) = U 1 (K A 1) (ι A 1) →
    ∀ (n : ℕ) (X : BasedSpace.{u}), Nonempty (Spaces.basedCells X) → ∀ x, T n X x = U n X x

end IndexGeometry.TOP05.CounitSpec
