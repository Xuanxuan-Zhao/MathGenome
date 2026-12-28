import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.EmbeddedComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace JointTopology.FrontierExamples
open SmoothManifolds Whitney
noncomputable section
abbrev E := SmoothManifolds.ModelData.Euclidean
abbrev chart := EmbeddedData.euclideanChart
abbrev Ambient (n : ℕ) := Manifold n .euclidean (E n)

def curve : Set (E 2) := {z | 0 < z 0 ∧ z 1 = z 0 ^ 2 * Real.sin (1 / z 0)}
def axis : Set (E 3) := {z | z 0 = 0 ∧ z 2 = 0}
def surface : Set (E 3) := {z | 0 < z 0 ∧ z 2 = z 0 * Real.sin (z 1 / z 0)}

def PairStrata {n : ℕ} {S : Ambient n} (A B : Stratum S) : Prop :=
  closure B.carrier = A.carrier ∪ B.carrier ∧
  ∃ D : Stratification S (A.carrier ∪ B.carrier) Bool, D.piece false = A ∧ D.piece true = B

def failuresType : Prop :=
  (∃ S : Ambient 2, chart 2 ∈ S.smoothStructure.val ∧
    ∃ A B : Stratum S, A.carrier = {0} ∧ B.carrier = curve ∧ A.dim = 0 ∧ B.dim = 1 ∧
      PairStrata A B ∧ ∃ a : A.carrier, a.val = 0 ∧
        ConditionA (chart 2) A B a ∧ ¬ ConditionB (chart 2) A B a) ∧
  (∃ S : Ambient 3, chart 3 ∈ S.smoothStructure.val ∧
    ∃ A B : Stratum S, A.carrier = axis ∧ B.carrier = surface ∧ A.dim = 1 ∧ B.dim = 2 ∧
      PairStrata A B ∧ ∃ a : A.carrier, a.val = 0 ∧ ¬ ConditionA (chart 3) A B a)
end
end JointTopology.FrontierExamples
