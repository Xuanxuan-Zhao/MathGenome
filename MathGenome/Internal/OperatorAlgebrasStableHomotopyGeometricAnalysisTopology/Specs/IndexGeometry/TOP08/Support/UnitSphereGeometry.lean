import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.StableReduction

noncomputable section
namespace IndexGeometry.TOP08.Support.UnitSphereGeometrySpec
open Stable Stable.UnitSphere TOP05.GrassSpec

def SquareSum : Prop := ∀ (v : Stable.UnitSphere.Seq) (N : ℕ),
  (∀ i, N ≤ i → v i = 0) → square v = ∑ i : Fin N, (v i.val)^2

def Formulas : Prop :=
  ∀ (U : RealTower), ordinaryTower.{0} ℝ U → ∀ n,
    ∃ S : Suspension.Ordinary (proj n) (proj (n+1)) (addLine U n),
      (∀ z, (S.lo z).down.val.2 0 = -1 ∧ (S.hi z).down.val.2 0 = 1 ∧
        ∀ i : ℕ, (S.lo z).down.val.2 (i+1) = 0 ∧ (S.hi z).down.val.2 (i+1) = 0) ∧
      ∀ x t, (S.band (x,t)).down.val.2 0 = 2 * (t : ℝ) - 1 ∧
        ∀ i : ℕ, (S.band (x,t)).down.val.2 (i+1) =
          Real.sqrt (1 - (2 * (t : ℝ) - 1)^2) * x.down.val.2 i
end IndexGeometry.TOP08.Support.UnitSphereGeometrySpec
