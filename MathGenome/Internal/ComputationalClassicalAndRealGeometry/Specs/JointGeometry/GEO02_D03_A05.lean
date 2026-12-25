import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Tagged

namespace Specs.JointGeometry.Amplifier

open WordDefs (Joined Path length)

noncomputable section

/-- The ordinary construction has linear size and short sides. Both endpoint
assertions hold, including with arbitrary disjoint passive cargo. -/
def TaggedAmplifier : Prop :=
  TaggedSizeBounds ∧ AllTaggedEndpoints ∧ TaggedPassiveEndpoints

/-- The positive final level is indexed by its predecessor (r).
The peak estimate concerns the actual vertices of every full joining path. -/
def FinalAmplifier : Prop :=
  ∀ r : ℕ,
    let S := letter (finalS (r + 1))
    let F := letter (finalF (r + 1))
    Fintype.card (FinalAlphabet (r + 1)) = 10 * (r + 1) + 2 ∧
      (finalRules r).length = 11 + 10 * r ∧
      (∀ p ∈ finalRules r, length p.1 ≤ 5 ∧ length p.2 ≤ 5) ∧
      S ≠ F ∧
      Joined (finalRules r) S F ∧
      ∀ vertices, Path (finalRules r) S F vertices →
        ∃ w ∈ vertices, exponent r + 2 ≤ length w

end

end Specs.JointGeometry.Amplifier
