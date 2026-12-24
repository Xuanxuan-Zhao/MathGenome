import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClFlat
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs

namespace YeChenII.ClLattesSpec

open ClFlatSpec (FullLattice FlatTorus FlatSphereHolomorphicOn)
open DiskSpec (S)
open RatdefsSpec (Rat)

/-- A holomorphic quotient of the flat torus by negation. -/
structure SignQuotientConditions (Λ : FullLattice) (π : FlatTorus Λ → S) : Prop where
  surjective : Function.Surjective π
  holomorphic : FlatSphereHolomorphicOn Λ Set.univ π
  fiber_iff : ∀ u v, π u = π v ↔ v = u ∨ v = -u

abbrev IsFlatSignQuotient_type :=
  (Λ : FullLattice) → (FlatTorus Λ → S) → Prop

abbrev IsFlatSignQuotient : IsFlatSignQuotient_type := SignQuotientConditions

/-- A full-lattice presentation with an integer dilation and a two-torsion translation. -/
structure PresentationData {d : ℕ} (f : Rat d) where
  lattice : FullLattice
  projection : FlatTorus lattice → S
  signQuotient : IsFlatSignQuotient lattice projection
  m : ℤ
  m_ge_two : 2 ≤ m
  beta : FlatTorus lattice
  beta_two_torsion : (2 : ℕ) • beta = 0
  semiconj : Function.Semiconj projection (fun u => m • u + beta) f.val

abbrev FlexiblePresentation_type := {d : ℕ} → Rat d → Type

abbrev FlexiblePresentation : FlexiblePresentation_type := @PresentationData

abbrev FlexibleLattes_type := {d : ℕ} → Rat d → Prop

def FlexibleLattes : FlexibleLattes_type := fun f => Nonempty (FlexiblePresentation f)

end YeChenII.ClLattesSpec
