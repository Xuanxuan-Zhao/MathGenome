import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLattes
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section

namespace YeChenII.ClSignSpec

open ClFlatSpec ClLattesSpec DiskSpec
open Set

abbrev flatSignLocalDegree_type := (Λ : FullLattice) → FlatTorus Λ → ℕ

abbrev flatSignBranchValues_type := (Λ : FullLattice) → (FlatTorus Λ → S) → Set S

/-- The ramification index of the quotient by negation. -/
def flatSignLocalDegree (Λ : FullLattice) (u : FlatTorus Λ) : ℕ := by
  classical
  exact if (2 : ℕ) • u = 0 then 2 else 1

/-- The images of the fixed points of the sign involution. -/
def flatSignBranchValues (Λ : FullLattice) (π : FlatTorus Λ → S) : Set S :=
  π '' flatTorsion Λ 2

abbrev flatSign_localDegree_type : Prop :=
  ∀ (Λ : FullLattice) (π : FlatTorus Λ → S), IsFlatSignQuotient Λ π →
    ∀ (u : FlatTorus Λ) (n : ℕ),
      HasFlatSphereMultiplicity Λ π u n ↔ n = flatSignLocalDegree Λ u

/-- Each fiber has total multiplicity two, with the points counted once each. -/
abbrev flatSign_degree_type : Prop :=
  ∀ (Λ : FullLattice) (π : FlatTorus Λ → S), IsFlatSignQuotient Λ π →
    ∀ y : S, (π ⁻¹' {y}).Finite ∧
      (∑ᶠ u : π ⁻¹' {y}, flatSignLocalDegree Λ u.val) = 2

abbrev flatSign_branchValues_type : Prop :=
  ∀ (Λ : FullLattice) (π : FlatTorus Λ → S), IsFlatSignQuotient Λ π →
    flatSignBranchValues Λ π =
      {y | ∃ u, π u = y ∧ HasFlatSphereMultiplicity Λ π u 2} ∧
    (flatSignBranchValues Λ π).Finite ∧ (flatSignBranchValues Λ π).ncard = 4

end YeChenII.ClSignSpec
