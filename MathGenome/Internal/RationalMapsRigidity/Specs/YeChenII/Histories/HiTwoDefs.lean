import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Leveldefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

open scoped ENNReal

noncomputable section

namespace YeChenII.HiTwoDefsSpec

open DiskSpec (S sphereInfty sphericalDist sphericalDistToSet UnitPhase rotationAt A)
open RatdefsSpec (Rat ratIterate)
open LeveldefsSpec (IsLevelComplement LevelComplementAvoidsOrbits levelDomain levelRadius)
open DegreeDefsSpec (criticalSet)
open D12Complex (SphereCoordinate sphereCoordinate)

abbrev IsTwoLevelSystem_type := {d : ℕ} → Rat d → S → (Fin 2 → Set S) → Prop

/-- Two admissible complements, indexed by zero and one, avoiding each other
and the forward orbits of the critical points and the marked point. -/
def IsTwoLevelSystem : IsTwoLevelSystem_type := fun f xStar H =>
  Disjoint (H 0) (H 1) ∧
    ∀ i, IsLevelComplement f (H i) ∧
      LevelComplementAvoidsOrbits f (H i) (insert xStar (criticalSet Set.univ f.val))

abbrev twoLevelDomain_type := {d : ℕ} → Rat d → (Fin 2 → Set S) → Fin 2 → ℕ → Set S

/-- The level domain in the chosen system. -/
def twoLevelDomain : twoLevelDomain_type := fun f H i j =>
  levelDomain f (H i) j

abbrev twoLevelRadius_type := {d : ℕ} → Rat d → (Fin 2 → Set S) → Fin 2 → ℕ → S → ℝ

/-- The spherical covering radius in the chosen system, zero off the domain. -/
def twoLevelRadius : twoLevelRadius_type := fun f H i j z =>
  levelRadius f (H i) j z

abbrev maxLevelRadius_type := {d : ℕ} → Rat d → (Fin 2 → Set S) → ℕ → S → ℝ

/-- The radius used for first-entry tests in the two systems. -/
def maxLevelRadius : maxLevelRadius_type := fun f H j z =>
  max (twoLevelRadius f H 0 j z) (twoLevelRadius f H 1 j z)

abbrev IsLevelSeparated_type :=
  {d : ℕ} → Rat d → (Fin 2 → Set S) → ℝ → Fin 2 → ℕ → S → Prop

/-- Separation from the chosen complement at the landing of the iterate.
The distance threshold is explicit, so it can be either σ or 2σ. -/
def IsLevelSeparated : IsLevelSeparated_type := fun f H δ i j z =>
  δ ≤ sphericalDistToSet (ratIterate f j z) (H i)

abbrev IsTwoLevelSeparation_type := {d : ℕ} → Rat d → (Fin 2 → Set S) → ℝ → Prop

/-- A common positive σ for which some system is separated by 2σ at
each point and each level. -/
def IsTwoLevelSeparation : IsTwoLevelSeparation_type := fun f H σ =>
  0 < σ ∧ ∀ (z : S) (j : ℕ), ∃ i, IsLevelSeparated f H (2 * σ) i j z

abbrev criticalCoordinateDistance_type := S → S → ℝ≥0∞

/-- The modulus of the inverse rotation coordinate centered at c, extended
by infinity at spherical distance π/2 from c. -/
def criticalCoordinateDistance : criticalCoordinateDistance_type := fun c y =>
  if sphericalDist y c = Real.pi / 2 then ⊤
  else ENNReal.ofReal (Real.tan (sphericalDist y c))

def criticalCoordinateDistance_rotation_type : Prop :=
  ∀ (k : SphereCoordinate) (u : UnitPhase) (c : S)
    (_ : c ∈ (sphereCoordinate k).source) (Z : ℂ),
    criticalCoordinateDistance c (A k u c 1 Z) = ENNReal.ofReal ‖Z‖

def criticalCoordinateDistance_antipode_type : Prop :=
  ∀ (k : SphereCoordinate) (u : UnitPhase) (c : S)
    (_ : c ∈ (sphereCoordinate k).source),
    criticalCoordinateDistance c (rotationAt k u c sphereInfty) = ⊤

end YeChenII.HiTwoDefsSpec
