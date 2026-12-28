import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEvenRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOddRing

noncomputable section
open P202Specs.CupProduct
namespace JointTopology.OrientedRings
open SphereRank Characteristic OddRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [-instance] AddCommGroup.toIntModule

variable {K : Type} [CommRing K] (μ : NaturalCohomologyRing.{0,0} ℤ)
  (ν : NaturalCohomologyRing.{0,0} K)

/-- The extra polynomial variable is the degree 2m Euler class.
Its square represents the integral top Pontryagin class after coefficient change. -/
def Even (m : ℕ) : Prop :=
  ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace P]
    [ContractibleSpace P] (U : Plane Y) (_ : Model U (2*m) P)
    (C : Complexification U.V),
    letI := (ν.ring (TopCat.of Y)).gradedRing
    letI := (ν.ring (TopCat.of Y)).algebra
    ∃ E : OddRing.Poly K m ≃ₐ[K] HStar K (TopCat.of Y),
      (∀ i : Fin (m-1), IsP μ C (i.val+1) (E (low (m := m) i))) ∧
      IsEuler U (E Polynomial.X) ∧ IsP μ C m (E (Polynomial.X ^ 2))

/-- Variable i corresponds to the Pontryagin class of index i+1. -/
def Odd (m : ℕ) : Prop :=
  ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace P]
    [ContractibleSpace P] (U : Plane Y) (_ : Model U (2*m+1) P)
    (C : Complexification U.V),
    letI := (ν.ring (TopCat.of Y)).gradedRing
    letI := (ν.ring (TopCat.of Y)).algebra
    ∃ D : MvPolynomial (Fin m) K ≃ₐ[K] HStar K (TopCat.of Y),
      ∀ i : Fin m, IsP μ C (i.val+1) (D (MvPolynomial.X i))

/-- TOP06-3.3 for any coefficient ring in which two is invertible. -/
def presentationType : Prop :=
  ∀ {R : Type} [CommRing R], IsUnit (2 : R) →
  ∀ (u : NaturalCohomologyRing.{0,0} ℤ) (v : NaturalCohomologyRing.{0,0} R)
    (m : ℕ), 1 ≤ m → Even u v m ∧ Odd u v m

end JointTopology.OrientedRings
