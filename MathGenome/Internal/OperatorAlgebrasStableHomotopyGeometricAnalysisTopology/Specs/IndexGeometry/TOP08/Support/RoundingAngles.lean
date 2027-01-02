import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_3

open scoped ContDiff Topology
open JointTopology.HandleData Set
namespace IndexGeometry.TOP08.Angles
open Surgery

abbrev Upper := {u : Plane // 0 ≤ u.2}
abbrev Quarter := {u : Plane // 0 ≤ u.1 ∧ 0 ≤ u.2}
abbrev Wide := {u : Plane // 0 ≤ u.2 ∨ u.1 ≤ 0}

def ExtendsSmoothly {S T : Set Plane} (f : S → T) : Prop :=
  ∀ x : S, x.val ≠ 0 → ∃ (U : Set Plane) (g : Plane → Plane),
    IsOpen U ∧ x.val ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
    ∀ᶠ y in 𝓝 x, g y.val = (f y).val

def Rescales (T : Set Plane) (k : ℝ) : Prop :=
  ∃ e : Upper ≃ₜ T,
    (∀ (r t : ℝ), 0 ≤ r → t ∈ Icc 0 Real.pi →
      ∀ x : Upper, x.val = ray r t → (e x).val = ray r (k * t)) ∧
    ExtendsSmoothly e ∧ ExtendsSmoothly e.symm

def sectorEquivType : Prop :=
  (∀ x : Upper, ∃ r t : ℝ, 0 ≤ r ∧ t ∈ Icc 0 Real.pi ∧ x.val = ray r t) ∧
  Rescales {u | 0 ≤ u.1 ∧ 0 ≤ u.2} (1/2) ∧
  Rescales {u | 0 ≤ u.2 ∨ u.1 ≤ 0} (3/2)
end IndexGeometry.TOP08.Angles
