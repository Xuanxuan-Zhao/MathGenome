import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSphereRank

noncomputable section
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.EvenRing
open SphereRank SphereGysinSpec EulerSpec BundleOrientationSpec Characteristic ProjectiveFormula
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [-instance] AddCommGroup.toIntModule

abbrev Poly (R : Type) [CommRing R] (m : ℕ) := MvPolynomial (Fin (m-1)) R

def Pontryagin {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
    (μ : NaturalCohomologyRing.{0,0} ℤ) {U : Plane X} (C : Complexification U.V)
    (i : ℕ) (x : HStar R (TopCat.of X)) : Prop :=
  ∃ v : H R (TopCat.of X) (4*i), x = DirectSum.of _ _ v ∧
    ∀ f, Rep (pontryaginValue μ C i) f → Rep v (fun s => (f s : R))

/-- In any compatible models, including the universal sphere step.
The polynomial variable X is the Euler class. -/
def presentationType : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (m : ℕ), 1 ≤ m →
  ∀ (U : Plane Y) (_ : U.V.rank = 2*m) (h : 0 < U.V.rank)
    (W : Plane (Sph U)) (_ : Splitting U W)
    (C : Complexification U.V) (B : Complexification W.V)
    (R : Type) [CommRing R] (μ : NaturalCohomologyRing.{0,0} ℤ)
    (ν : NaturalCohomologyRing.{0,0} R),
    letI := (ν.ring (TopCat.of Y)).gradedRing
    letI := (ν.ring (TopCat.of Y)).algebra
    letI := (ν.ring (TopCat.of (Sph U))).gradedRing
    letI := (ν.ring (TopCat.of (Sph U))).algebra
    (∃ b : Poly R m ≃ₐ[R] HStar R (TopCat.of (Sph U)),
      ∀ i : Fin (m-1), Pontryagin (U := W) μ B (i.val+1) (b (MvPolynomial.X i))) →
    let jstar := ν.pullback (piS U.V U.g)
    Function.Surjective jstar ∧
    ∃ (a : Polynomial (Poly R m) ≃ₐ[R] HStar R (TopCat.of Y))
      (e : H R (TopCat.of Y) U.V.rank),
      (∀ c : Z (constLine R Y) U.V.rank, cl c = orientedEuler U.V U.O R h U.t →
        Rep e c.val.val) ∧
      a Polynomial.X = DirectSum.of _ _ e ∧
      (∀ i : Fin (m-1), Pontryagin (U := U) μ C (i.val+1)
        (a (Polynomial.C (MvPolynomial.X i)))) ∧
      Function.Injective (fun x => x * a Polynomial.X) ∧
      ∀ x, jstar x = 0 ↔ ∃ y, x = y * a Polynomial.X

end JointTopology.EvenRing
