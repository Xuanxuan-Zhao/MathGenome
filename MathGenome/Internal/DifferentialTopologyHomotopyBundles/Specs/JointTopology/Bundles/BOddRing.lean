import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSphereRank
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.OddRing
open SphereRank EulerSpec SphereGysinSpec BundleOrientationSpec Characteristic ProjectiveFormula
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev Poly (K : Type) [CommRing K] (m : ℕ) := Polynomial (MvPolynomial (Fin (m-1)) K)
abbrev low {K : Type} [CommRing K] {m : ℕ} (i : Fin (m-1)) : Poly K m :=
  Polynomial.C (MvPolynomial.X i)
variable {K X : Type} [CommRing K] [TopologicalSpace X]
  (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} K)

def IsP {V : VBundle ℝ X} (C : Complexification V) (i : ℕ)
    (x : HStar K (TopCat.of X)) : Prop :=
  ∃ p : H K (TopCat.of X) (4*i), DirectSum.of _ _ p = x ∧
    ∀ f, Rep (pontryaginValue μ C i) f → Rep p (fun s => (f s : K))

def IsEuler (W : Plane X) (x : HStar K (TopCat.of X)) : Prop :=
  ∃ (h : 0 < W.V.rank) (e : H K (TopCat.of X) W.V.rank), DirectSum.of _ _ e = x ∧
    ∀ b : Z (constLine K X) W.V.rank, cl b = orientedEuler W.V W.O K h W.t →
      Rep e b.val.val

def EvenPresentation (m : ℕ) (W : Plane X) : Prop :=
  letI := (ν.ring (TopCat.of X)).gradedRing
  letI := (ν.ring (TopCat.of X)).algebra
  ∃ (B : Complexification W.V) (E : Poly K m ≃ₐ[K] HStar K (TopCat.of X)),
    (∀ i : Fin (m-1), IsP μ B (i.val+1) (E (low (m := m) i))) ∧
    IsEuler W (E Polynomial.X) ∧ IsP μ B m (E (Polynomial.X ^ 2))

def stepType : Prop :=
  ∀ {K : Type} [CommRing K], IsUnit (2 : K) →
  ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} K)
    (m : ℕ), 0 < m →
  ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace P]
    [ContractibleSpace P] (U : Plane Y) (_ : Model U (2*m+1) P) (C : Complexification U.V),
    (∀ [T2Space (Sph U)] (W : Plane (Sph U)), Model W (2*m) P → EvenPresentation μ ν m W) →
    letI := (ν.ring (TopCat.of Y)).gradedRing
    letI := (ν.ring (TopCat.of Y)).algebra
    letI := (ν.ring (TopCat.of (Sph U))).gradedRing
    letI := (ν.ring (TopCat.of (Sph U))).algebra
    let r := ν.pullback (piS U.V U.g)
    ∃ (D : Poly K m ≃ₐ[K] HStar K (TopCat.of Y)) (a : C(Sph U,Sph U)),
      (∀ i : Fin (m-1), IsP μ C (i.val+1) (D (low (m := m) i))) ∧
      IsP μ C m (D Polynomial.X) ∧ Anti U a ∧ Function.Injective r ∧
      (∀ y, ν.pullback (TopCat.ofHom a) y = y ↔ y ∈ Set.range r) ∧
      ∃ (W : Plane (Sph U)) (_ : Model W (2*m) P) (F : Splitting U W)
        (_ : Reflection U W F a) (B : Complexification W.V) (e : HStar K (TopCat.of (Sph U))),
        IsEuler W e ∧ ν.pullback (TopCat.ofHom a) e = -e ∧
        (∀ i : Fin (m-1), IsP μ B (i.val+1) (r (D (low (m := m) i)))) ∧
        IsP μ B m (r (D Polynomial.X)) ∧ r (D Polynomial.X) = e ^ 2
end JointTopology.OddRing
