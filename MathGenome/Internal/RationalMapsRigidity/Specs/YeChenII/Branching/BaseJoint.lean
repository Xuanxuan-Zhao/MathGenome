import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs

open Set Filter

namespace YeChenII.BaseJointSpec

open D12Complex (SphereCoordinate)
open D12Complex.Mobius (Coefficients Regular mobiusMap)
open DiskSpec (S A UnitPhase planeSphericalDeriv sphereInfty mobiusSimilarityChart)
open IsolationSpec (JointIsolatedReturn ChartIdentityLimit)
open LimitSpec (FreeUltrafilter freeFilter jointFilter InnerTendsto)
open RatdefsSpec (Rat)

/-- The physical chart is replaced by the spherical chart at its center with
scale equal to its plane-to-sphere derivative norm. The scale limit is inner. -/
def baseJoint_type : Prop :=
  ∀ (d : ℕ → ℕ) (f : ∀ l, Rat (d l)) (outer inner : FreeUltrafilter)
    (h : ℕ × ℕ → ℕ) (P : ℕ × ℕ → ℂ → S) (M : ℕ × ℕ → ℂ → ℂ)
    (R r δ : ℝ),
    JointIsolatedReturn d f outer inner h P M R r δ →
    let s := fun a => planeSphericalDeriv (P a) 0
    InnerTendsto (freeFilter outer) (freeFilter inner) (fun l n => s (l, n)) 0 ∧
    ∃ (c : ℕ × ℕ → SphereCoordinate) (phase : ℕ × ℕ → UnitPhase),
      (∀ᶠ a in jointFilter (freeFilter outer) (freeFilter inner),
        P a 0 ∈ (D12Complex.sphereCoordinate (c a)).source ∧ 0 < s a) ∧
      ChartIdentityLimit (jointFilter (freeFilter outer) (freeFilter inner))
        (fun a => (f a.1).val) h (fun a => A (c a) (phase a) (P a 0) (s a))
        (fun _ => univ) univ

/-- In an affine coordinate fixed during the inner limit, with a critical
point at infinity, the plane conclusion also holds in the input similarities. -/
def baseJointAffine_type : Prop :=
  ∀ (d : ℕ → ℕ) (f : ∀ l, Rat (d l)) (outer inner : FreeUltrafilter)
    (h : ℕ × ℕ → ℕ) (C : ℕ → Coefficients) (p b : ℕ × ℕ → ℂ)
    (M : ℕ × ℕ → ℂ → ℂ) (R r δ : ℝ),
    (∀ l, Regular (C l) ∧ mobiusMap (C l) sphereInfty ∈
      DegreeDefsSpec.criticalSet univ (f l).val) →
    let P := fun a : ℕ × ℕ => mobiusSimilarityChart (C a.1) (p a) (b a)
    JointIsolatedReturn d f outer inner h P M R r δ →
    ChartIdentityLimit (jointFilter (freeFilter outer) (freeFilter inner))
      (fun a => (f a.1).val) h P (fun _ => univ) univ

end YeChenII.BaseJointSpec
