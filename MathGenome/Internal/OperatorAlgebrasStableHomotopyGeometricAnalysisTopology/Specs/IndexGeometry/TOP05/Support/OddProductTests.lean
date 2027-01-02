import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddIndependence

noncomputable section
namespace IndexGeometry.TOP05.OddProductTestsSpec
open JointGeometry.Spectra.Specs UniversalHomologySpec OddPowerSpec SmashSpec ProductSpec
open P202Specs.RelativeSingularChains (Pair)
open scoped DirectSum
variable {p : ℕ} {X : Pair.{0}}
abbrev coordDeg (u : ℕ) := if u = 0 then 1 else 2*u

def coordClass (c : Cups p X) (B : Beta p) (x : Coh p X 1) :
    (u : ℕ) → Coh p X (coordDeg u)
  | 0 => x
  | k+1 => regrade (by simp [coordDeg,Nat.mul_comm]) (iterateCup c (B X 1 x) k)

def tupleDegree (l : List ℕ) := (l.map coordDeg).sum

def tupleClass (c : Cups p X) (B : Beta p) :
    (ℕ → Coh p X 1) → (b : List ℕ) → Coh p X (tupleDegree b)
  | _, [] => 0
  | xs, [u] => regrade (by simp [tupleDegree]) (coordClass c B (xs 0) u)
  | xs, u::v::l => c _ _ (coordClass c B (xs 0) u)
      (tupleClass c B (fun i => xs (i+1)) (v::l))

def productTests : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
  ∀ (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
  ∀ t : List ℕ, t ≠ [] →
  ∃ W : BasedSpace.{0}, Nonempty (Spaces.basedCells W) ∧
    ∃ (xs : ℕ → Coh p (pt W) 1) (φ : (⨁ i : ℕ, ↥(Coh p (pt W) i)) →+ ZMod p),
    ∀ c : Cups p (pt W), IsCup c → ∀ b : List ℕ, b.length = t.length →
      φ (DirectSum.of (fun i : ℕ => ↥(Coh p (pt W) i)) _ (tupleClass c B xs b)) =
        if b = t then 1 else 0
end IndexGeometry.TOP05.OddProductTestsSpec
