import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Leveldefs

open Set
open D12Complex (sphereCoordinate)

namespace YeChenII.LevelGeometrySpec

open DiskSpec (S A UnitPhase sphericalArea)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)
open CoverdefsSpec (IsUniformlyThick)
open LeveldefsSpec (IsLevelComplement levelDomain levelRadius)

/-- Each level is open, and its full inverse image is the next, nested level. -/
def levelDomain_relations_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S), IsLevelComplement f H →
    ∀ n : ℕ, IsOpen (levelDomain f H n) ∧
      levelDomain f H (n + 1) = ratIterate f 1 ⁻¹' levelDomain f H n ∧
      levelDomain f H (n + 1) ⊆ levelDomain f H n

/-- All levels share the same thickness constants. -/
def levelDomain_thick_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S), IsLevelComplement f H →
    IsUniformlyThick (range (levelDomain f H))

/-- The complement of each level has zero spherical area. -/
def levelDomain_fullArea_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S), IsLevelComplement f H →
    ∀ n : ℕ, sphericalArea (levelDomain f H n)ᶜ = 0 ∧
      sphericalArea (levelDomain f H n) = sphericalArea univ

/-- The radii decrease at every point and tend uniformly to zero on the Julia set. -/
def levelRadius_decay_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S), IsLevelComplement f H →
    (∀ z : S, Antitone (fun n => levelRadius f H n z)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ juliaSet f, levelRadius f H n z < ε

/-- One closed coordinate disk size and one pair of comparison constants work at all levels. -/
def levelRadius_controlledDisk_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S), IsLevelComplement f H →
    ∃ a l h : ℝ, 0 < a ∧ 0 < l ∧ 0 < h ∧
      ∀ n : ℕ, ∀ z ∈ levelDomain f H n, ∀ c (u : UnitPhase),
        z ∈ (sphereCoordinate c).source →
        ∀ w ∈ A c u z (levelRadius f H n z) '' Metric.closedBall 0 (4 * a),
          w ∈ levelDomain f H n ∧
            l * levelRadius f H n z ≤ levelRadius f H n w ∧
            levelRadius f H n w ≤ h * levelRadius f H n z

end YeChenII.LevelGeometrySpec
