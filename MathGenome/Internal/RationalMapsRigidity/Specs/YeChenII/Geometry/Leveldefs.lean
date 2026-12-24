import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

open scoped ENNReal

noncomputable section

namespace YeChenII.LeveldefsSpec

open DiskSpec (S sphericalDiam)
open CoverdefsSpec (IsUniformlyPerfect coveringRadius)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet forwardOrbit)

abbrev HasZeroSphericalLength_type := Set S → Prop

/-- The null-set criterion for one-dimensional Hausdorff measure in the spherical
distance. A countable cover can have arbitrarily small diameters and diameter sum. -/
def HasZeroSphericalLength (H : Set S) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ U : ℕ → Set S, H ⊆ ⋃ i, U i ∧
      (∀ i, ENNReal.ofReal (sphericalDiam (U i)) ≤ ε) ∧
      (∑' i, ENNReal.ofReal (sphericalDiam (U i))) < ε

abbrev IsLevelComplement_type := {d : ℕ} → Rat d → Set S → Prop

/-- The admissible compact complement of the initial level. The singleton family
uniform perfectness predicate includes compactness of its sole member. -/
def IsLevelComplement {d : ℕ} (f : Rat d) (H : Set S) : Prop :=
  2 ≤ d ∧ H.Nonempty ∧ H ⊂ juliaSet f ∧
    IsUniformlyPerfect {H} ∧ ratIterate f 1 '' H = H ∧ HasZeroSphericalLength H

abbrev LevelComplementAvoidsOrbits_type := {d : ℕ} → Rat d → Set S → Set S → Prop

/-- The complement avoids the complete forward orbit of every specified starting
point, including the starting point itself. -/
def LevelComplementAvoidsOrbits {d : ℕ} (f : Rat d) (H E : Set S) : Prop :=
  ∀ x ∈ E, Disjoint H (forwardOrbit f x)

abbrev levelDomain_type := {d : ℕ} → Rat d → Set S → ℕ → Set S

/-- The complement of the full preimage of the seed set at level n. -/
def levelDomain {d : ℕ} (f : Rat d) (H : Set S) (n : ℕ) : Set S :=
  (ratIterate f n ⁻¹' H)ᶜ

abbrev levelRadius_type := {d : ℕ} → Rat d → Set S → ℕ → S → ℝ

/-- The spherical covering radius of the level, extended by zero off the level. -/
def levelRadius {d : ℕ} (f : Rat d) (H : Set S) (n : ℕ) (z : S) : ℝ :=
  coveringRadius (levelDomain f H n) z

def levelRadius_eq_zero_of_not_mem_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S) (n : ℕ) (z : S),
    z ∉ levelDomain f H n → levelRadius f H n z = 0

end YeChenII.LeveldefsSpec
