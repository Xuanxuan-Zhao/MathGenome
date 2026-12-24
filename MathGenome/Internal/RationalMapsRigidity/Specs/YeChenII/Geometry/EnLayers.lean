import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.LevelGeometry
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

open Set
open D12Complex (sphereCoordinate)

namespace YeChenII.EnLayersSpec

open DiskSpec (S A UnitPhase sphericalArea)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet forwardOrbit)
open DegreeDefsSpec (criticalSet localDegree)
open CoverdefsSpec (IsUniformlyThick)
open LeveldefsSpec (IsLevelComplement levelDomain levelRadius)

/-- The power comparison at a Julia critical point holds at every level, with
constants independent of the level. -/
def criticalRadiusComparison {d : ℕ} (f : Rat d) (H : Set S) : Prop :=
  ∀ p ∈ criticalSet univ f.val, p ∈ juliaSet f → Disjoint H (forwardOrbit f p) →
    ∃ l h : ℝ, 0 < l ∧ 0 < h ∧ ∀ n : ℕ,
      l * levelRadius f H (n + 1) p ^ localDegree f.val p ≤ levelRadius f H n (f.val p) ∧
      levelRadius f H n (f.val p) ≤ h * levelRadius f H (n + 1) p ^ localDegree f.val p

def levelRadius_critical_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S), IsLevelComplement f H → criticalRadiusComparison f H

/-- Proposition 3.6 for the levels associated with a single admissible complement. -/
def levelLayers_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S), IsLevelComplement f H →
    IsUniformlyThick (range (levelDomain f H)) ∧
    (∀ n : ℕ, IsOpen (levelDomain f H n) ∧
      levelDomain f H (n + 1) = ratIterate f 1 ⁻¹' levelDomain f H n ∧
      levelDomain f H (n + 1) ⊆ levelDomain f H n ∧
      sphericalArea (levelDomain f H n)ᶜ = 0 ∧
      sphericalArea (levelDomain f H n) = sphericalArea univ) ∧
    (∀ z : S, Antitone (fun n => levelRadius f H n z)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ juliaSet f, levelRadius f H n z < ε) ∧
    (∃ a l h : ℝ, 0 < a ∧ 0 < l ∧ 0 < h ∧
      ∀ n : ℕ, ∀ z ∈ levelDomain f H n, ∀ c (u : UnitPhase),
        z ∈ (sphereCoordinate c).source →
        ∀ w ∈ A c u z (levelRadius f H n z) '' Metric.closedBall 0 (4 * a),
          w ∈ levelDomain f H n ∧
            l * levelRadius f H n z ≤ levelRadius f H n w ∧
            levelRadius f H n w ≤ h * levelRadius f H n z) ∧
    criticalRadiusComparison f H

end YeChenII.EnLayersSpec
