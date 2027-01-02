import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CompanionLoop
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.LinearLoop
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace IndexGeometry.AN10.MonomialRank
open Specs.IndexGeometry.AN10.BasedLoop Specs.IndexGeometry.AN10.CompanionLoop
open D01.LinearLoop Riesz
open scoped Matrix.Norms.L2Operator

def coeff (k j : ℕ) : Mat ℂ 1 := if j = k then 1 else 0

def pencil (d k : ℕ) := companion d (coeff k)

def slope (d k : ℕ) := (pencil d k 1 - pencil d k 0) * Ring.inverse (pencil d k 1)

def Expected : Prop :=
  ∀ d k : ℕ, k ≤ d →
    let b := slope d k
    (∀ z : ℂ, pencil d k z * Ring.inverse (pencil d k 1) = 1 + (z-1) • b ∧
      (1 + (z-1) • b).det = z ^ k ∧
      z ^ k = (b.charpoly.roots.map (fun w => 1 + (z-1)*w)).prod) ∧
    b.charpoly.roots = Multiset.replicate k 1 + Multiset.replicate (1+d*1-k) 0 ∧
    admissible b ∧ (cut b).trace = (b.charpoly.roots.map step).sum ∧
    (cut b).trace = k ∧ (cut b).rank = k ∧ (projection b).rank = k

end IndexGeometry.AN10.MonomialRank
