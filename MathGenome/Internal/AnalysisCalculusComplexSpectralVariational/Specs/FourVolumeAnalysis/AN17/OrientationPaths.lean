import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Connected.PathConnected

namespace Specs.FourVolumeAnalysis.AN17

def orientationPathsType : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    JoinedIn {B : Matrix (Fin n) (Fin n) ℝ | B.det ≠ 0} A
      (if 0 < A.det then 1 else
        Matrix.diagonal (fun i => if i = ⟨0, hn⟩ then -1 else 1))

end Specs.FourVolumeAnalysis.AN17
