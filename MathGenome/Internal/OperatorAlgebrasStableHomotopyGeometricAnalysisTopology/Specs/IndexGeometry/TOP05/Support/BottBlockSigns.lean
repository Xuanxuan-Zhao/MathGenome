import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottDiagonalProduct

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.BottBlockSignsSpec
open BottDiagonalMapSpec BottDiagonalProductSpec
open OrthogonalSpec ConfigurationSpec ConnectiveSpec
open CentralSpec PermutationSpec
abbrev evalBlock (M : Model) (k : ℕ) (x : M.Z.obj.stage k) :=
  interpret (M.w k) (backChart M k x)

def PairSign (M : Model) : Prop :=
  ∀ i j n m (x : CubeAt M.Z i n) (y : CubeAt M.Z j m) (z : CubeAt M.Z (i+j) (n+2+m)),
    (∀ (s : Fin (n+2) → I) (t : Fin (m+2) → I),
      evalBlock M (i+j) (z (show Fin ((n+2)+(m+2)) → I from Fin.append s t)) =
        combine M.m (evalBlock M i (x s)) (evalBlock M j (y t))) →
    raw M z = (-1 : ℤ)^(i*j) * (raw M x * raw M y)

def StepSign (M : Model) : Prop :=
  ∀ k n (x : CubeAt M.Z k n) (y : CubeAt M.Z (k+1) (n+1)),
    (∀ (v : Fin (n+2) → I) (s : I),
      evalBlock M (k+1) (y (Fin.snoc v s)) =
        rotatePoint (finRotate (k+1)) (combine M.m (evalBlock M k (x v))
          (insertPoint M.m (fun t => M.f t) (M.a (circle 0 s) M.m.one)))) →
    raw M y = -M.ε * raw M x

def LocSign (M : Model) : Prop :=
  ∀ n (x : CubeAt (spectrum M.a M.v) 2 n) (y : CubeAt M.Z 2 n),
    (∀ v, evalBlock M 2 (y v) = insertPoint M.m (fun t => M.f t) (x v)) →
    raw M y = M.c n (cls (spectrum M.a M.v) n (k := 2) (n := n) (by omega) x)

def signs : Prop := ∀ M : Model, StepSign M ∧ LocSign M ∧ PairSign M
end IndexGeometry.TOP05.BottBlockSignsSpec
