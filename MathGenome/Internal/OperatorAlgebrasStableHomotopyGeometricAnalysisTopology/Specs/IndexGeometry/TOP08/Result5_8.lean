import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.QuaternionEuler
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_1

noncomputable section
open scoped Quaternion ContDiff
namespace IndexGeometry.TOP08.QuaternionClutch

/-- Unit vectors in the preferred frame. The frame changes in Presents are isometries. -/
abbrev UnitTotal (E : Core) :=
  {p : E.TotalSpace // ‖@id ℍ p.2‖ = 1}

/-- A closed smooth seven-manifold presented by product charts into the
standard embedded spheres S⁴ × S³. Smoothness of changes of coordinates
is expressed by ambient smooth extensions in both directions. -/
def ClosedSphereBundle (E : Core) : Prop :=
  CompactSpace (UnitTotal E) ∧ T2Space (UnitTotal E) ∧
  SecondCountableTopology (UnitTotal E) ∧ Module.finrank ℝ ℍ = 4 ∧
  ∃ c : Bool → OpenPartialHomeomorph (UnitTotal E) (S4 × S3),
    (∀ p, ∃ i, p ∈ (c i).source) ∧
    (∀ i, (c i).source = {p | p.val.1 ∈ patch i} ∧
      (c i).target = {q | q.1 ∈ patch i} ∧
      ∀ p ∈ (c i).source, ((c i p).1, (c i p).2.val) = E.localTriv i p.val) ∧
    ∀ i k, ∃ F : ℍ × ℍ → ℍ, ∀ p ∈ (c i).source ∩ (c k).source,
      let z := ((c i p).1.val.1, (c i p).2.val)
      ContDiffAt ℝ ∞ F z ∧ (c k p).1 = (c i p).1 ∧ (c k p).2.val = F z

def bundleHomotopySphereSpec : Prop :=
  ∀ h j : ℤ, (∃ E : Core, Presents E h j) ∧
    ∀ E : Core, Presents E h j →
      ClosedSphereBundle E ∧
      (Nonempty (ContinuousMap.HomotopyEquiv (UnitTotal E) (Geometry.StandardSphere 7)) ↔
        |h+j| = 1)

end IndexGeometry.TOP08.QuaternionClutch
