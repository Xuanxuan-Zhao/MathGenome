import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLattes
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

namespace YeChenII.ClExactSpec

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open ClLattesSpec (FlexiblePresentation FlexibleLattes)

/-- Every sufficiently late iterate of a flexible Lattès map sends a given
nonempty open set onto the sphere. -/
abbrev flexiblePresentation_eventually_image_eq_univ_type : Prop :=
  ∀ {d : ℕ} {f : Rat d}, FlexiblePresentation f →
    ∀ V : Set S, IsOpen V → V.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ratIterate f n '' V = Set.univ

/-- The Julia set of a flexible Lattès map is the entire sphere. -/
abbrev flexibleLattes_juliaSet_eq_univ_type : Prop :=
  ∀ {d : ℕ} {f : Rat d}, FlexibleLattes f → DynSpec.juliaSet f = Set.univ

end YeChenII.ClExactSpec
