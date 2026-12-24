import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSign
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Maps

namespace YeChenII.ClInducedSpec

open ClFlatSpec ClLattesSpec ClSignSpec DiskSpec RatdefsSpec DegreeDefsSpec

/-- The affine map descends through the holomorphic sign quotient to a unique
rational map of degree (m^2). -/
def flatSign_induced_type : Prop :=
  ∀ (Λ : FullLattice) (π : FlatTorus Λ → S), IsFlatSignQuotient Λ π →
    ∀ (m : ℤ), 2 ≤ m → ∀ β : FlatTorus Λ, (2 : ℕ) • β = 0 →
      ∃! f : Rat (m.toNat ^ 2), Function.Semiconj π (fun u => m • u + β) f.val

/-- Ramification indices in the affine semiconjugacy. -/
def flatSign_induced_localDegree_type : Prop :=
  ∀ (Λ : FullLattice) (π : FlatTorus Λ → S), IsFlatSignQuotient Λ π →
    ∀ (m : ℤ), 2 ≤ m → ∀ β : FlatTorus Λ, (2 : ℕ) • β = 0 →
      ∀ {d : ℕ} (f : Rat d), Function.Semiconj π (fun u => m • u + β) f.val →
        ∀ u, localDegree f.val (π u) * flatSignLocalDegree Λ u =
          flatSignLocalDegree Λ (m • u + β)

/-- Every rational map with the given semiconjugacy has the stated degree. -/
def flatSign_induced_degree_type : Prop :=
  ∀ (Λ : FullLattice) (π : FlatTorus Λ → S), IsFlatSignQuotient Λ π →
    ∀ (m : ℤ), 2 ≤ m → ∀ β : FlatTorus Λ, (2 : ℕ) • β = 0 →
      ∀ {d : ℕ} (f : Rat d),
        Function.Semiconj π (fun u => m • u + β) f.val → d = m.toNat ^ 2

end YeChenII.ClInducedSpec
