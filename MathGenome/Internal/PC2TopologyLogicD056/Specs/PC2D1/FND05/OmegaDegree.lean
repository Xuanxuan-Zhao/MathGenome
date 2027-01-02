import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniversalMachine
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RealOperations
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CylinderWeight

namespace PC2D1.FND05.OmegaDegree
open BinaryTrees PrefixMachine SequenceTrees WordWeight RationalCodes MetricNames
open Filter Topology
noncomputable section

def probability (U : Machine) : ℝ :=
  (∑' p : {p // (U.val p).Dom}, wordWeight p.val).toReal

def numerator (a : Cantor) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * numerator a n + (a n).toNat

def Expansion (x : ℝ) (a : Cantor) : Prop :=
  ∀ n, (grid n (numerator a n) : ℝ) < x ∧ x < (grid n (numerator a n + 1) : ℝ)

def Spec : Prop :=
  ∀ U : Machine, Universal U →
    0 < probability U ∧ probability U < 1 ∧
    (∀ r : ℚ, probability U ≠ (r : ℝ)) ∧
    ¬ ComputablePoint center (probability U) ∧
    Enumeration.CE (RealOperations.lower (probability U)) ∧
    Oracle.turingLE (RealOperations.lower (probability U)) Oracle.K ∧
    ∃ (q : ℕ → ℚ) (e : ℕ) (a : Cantor),
      Primrec (fun s => RationalCodes.code (q s)) ∧ Monotone q ∧
      Tendsto (fun s => (q s : ℝ)) atTop (𝓝 (probability U)) ∧
      (∀ p, Register.phi e (BinaryTrees.code p) = Part.map BinaryTrees.code (U.val p)) ∧
      Expansion (probability U) a ∧
      (∀ n s, grid n (numerator a n) < q s → ∀ p : BitWord, p.length ≤ n →
        ((U.val p).Dom ↔ BoundedRun.H e (BinaryTrees.code p) s = 1)) ∧
      Oracle.turingLE (asSet a) (RealOperations.lower (probability U)) ∧
      Oracle.turingEquiv (asSet a) Oracle.K

end
end PC2D1.FND05.OmegaDegree
