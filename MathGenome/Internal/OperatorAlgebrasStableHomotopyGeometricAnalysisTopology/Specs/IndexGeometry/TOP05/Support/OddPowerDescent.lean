import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerDiagonal
noncomputable section
open CategoryTheory
universe w
namespace IndexGeometry.TOP05.OddDescentSpec
open ProductSpec OddDiagonalSpec
variable {p n : ℕ} {X : TopCat.{w}}
def firstPrimitive (a : Co X n (ZMod p)) : Tensor X →ₗ[ℤ] ZMod p :=
  OddDiagonalSpec.extend fun l => match l with
    | [] => 0
    | c :: w => evalCell a c * evaluate (d a) (pureWord w)

def factor (p n : ℕ) : ZMod p :=
  (-1)^((n+1)*((p-1)/2)) * (Nat.factorial ((p-1)/2) : ZMod p)

abbrev Functional (X : TopCat.{w}) (p : ℕ) := Tensor X →ₗ[ℤ] ZMod p
def Descent (p n : ℕ) : Prop :=
  ∀ {X : TopCat.{w}} (a : Co X n (ZMod p)),
    ∃ F : ℕ → Functional X p, F 0 = factor p n • evaluate a ∧
      F (p-1) = firstPrimitive a ∧
      (∀ j < p-1, ∀ u (z : Tensor X), z ∈ piece X p u →
        F (j+1) (step p j (t X) z) = F j (dT X z)) ∧
      ∀ {Y : TopCat.{w}} (f : Y ⟶ X), pull f (d a) = 0 →
        ∀ j ∈ Finset.range (p-1+1), j ≠ 0 → ∀ u (z : Tensor Y), z ∈ piece Y p u →
          F j (OddDiagonalSpec.push f z) = 0
def result : Prop := ∀ p : ℕ, p.Prime → Odd p → ∀ n, Descent.{w} p n
end IndexGeometry.TOP05.OddDescentSpec
