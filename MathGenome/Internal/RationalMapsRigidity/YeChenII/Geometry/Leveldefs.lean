import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Leveldefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Coverdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn

noncomputable section

namespace YeChenII
open DiskSpec (S)

@[inherit_doc LeveldefsSpec.HasZeroSphericalLength]
def HasZeroSphericalLength (H : Set S) : Prop :=
  LeveldefsSpec.HasZeroSphericalLength H

@[inherit_doc LeveldefsSpec.IsLevelComplement]
def IsLevelComplement {d : ℕ} (f : Rat d) (H : Set S) : Prop :=
  2 ≤ d ∧ H.Nonempty ∧ H ⊂ juliaSet f ∧
    IsUniformlyPerfect {H} ∧ ratIterate f 1 '' H = H ∧ HasZeroSphericalLength H

@[inherit_doc LeveldefsSpec.LevelComplementAvoidsOrbits]
def LevelComplementAvoidsOrbits {d : ℕ} (f : Rat d) (H E : Set S) : Prop :=
  ∀ x ∈ E, Disjoint H (forwardOrbit f x)

@[inherit_doc LeveldefsSpec.levelDomain]
def levelDomain {d : ℕ} (f : Rat d) (H : Set S) (n : ℕ) : Set S :=
  (ratIterate f n ⁻¹' H)ᶜ

@[inherit_doc LeveldefsSpec.levelRadius]
def levelRadius {d : ℕ} (f : Rat d) (H : Set S) (n : ℕ) (z : S) : ℝ :=
  coveringRadius (levelDomain f H n) z

theorem levelRadius_eq_zero_of_not_mem {d : ℕ} (f : Rat d) (H : Set S) (n : ℕ)
    (z : S) (hz : z ∉ levelDomain f H n) : levelRadius f H n z = 0 := by
  change CoverdefsSpec.coveringRadius (levelDomain f H n) z = 0
  have h : ¬ ∃ p, CoverdefsSpec.IsPointedDiskCover (levelDomain f H n) z p :=
    fun ⟨_, hp⟩ => hz hp.1
  exact dite_eq_right h

end YeChenII
