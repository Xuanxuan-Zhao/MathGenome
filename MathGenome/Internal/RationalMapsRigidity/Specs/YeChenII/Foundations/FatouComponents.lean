import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Proper
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs

open Set Filter

namespace YeChenII.FatouComponentsSpec

open DiskSpec (S sphericalDist)
open DynSpec (fatouSet fatouComponent HasExactPeriod)
open RatdefsSpec (Rat ratIterate)
open CyclesSpec (cycleOf returnMultiplier cycleBasin)

/-- The restriction to a Fatou component is proper and onto the component
through its image point. -/
def fatouComponent_proper_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) {x : S}, x ∈ fatouSet f →
    ProperSpec.ProperOn (M := .sphere) (N := .sphere)
      (fatouComponent f x) (fatouComponent f (f.val x)) f.val ∧
    SurjOn f.val (fatouComponent f x) (fatouComponent f (f.val x))

/-- Each Fatou component of a degree at least two map has the disk as its
universal cover, with arbitrary choice of basepoint. -/
def fatouComponent_diskCover_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ {x : S}, x ∈ fatouSet f →
    ∀ y ∈ fatouComponent f x, ∃ p : ℂ → S,
      CoverdefsSpec.IsPointedDiskCover (fatouComponent f x) y p

/-- On the Fatou component through an attracting periodic point, every
residue class of the iterates tends locally uniformly to its cycle point. -/
def fatouComponent_attracting_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) {a : S} {p : ℕ}, (hp : HasExactPeriod f a p) →
    ‖returnMultiplier f a p‖ < 1 →
    a ∈ fatouSet f ∧
    (∀ j < p, LimitSpec.TendstoLocallyUniformlyOn atTop sphericalDist
      (fun _ => fatouComponent f a) (fun n => ratIterate f (p * n + j))
      (fatouComponent f a) (fun _ => ratIterate f j a)) ∧
    fatouComponent f a ⊆ cycleBasin (cycleOf f a ⟨p, hp⟩)

end YeChenII.FatouComponentsSpec
