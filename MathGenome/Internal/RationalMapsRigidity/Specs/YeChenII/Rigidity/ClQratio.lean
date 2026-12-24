import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQuadCalc

open Set MeasureTheory
open D12Complex (sphereCoordinate)
open scoped ENNReal Topology

noncomputable section

namespace YeChenII.ClQratioSpec

open ClQuadSpec DiskSpec DegreeDefsSpec RatdefsSpec

/-- The polynomial Q evaluated in the chosen affine coordinate. -/
def branchPolynomial (B : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ s ∈ B, (z - s)

abbrev branchPolynomial_type := Finset ℂ → ℂ → ℂ

/-- The quadratic differential dz²/Q, with reciprocal coefficient 1 at infinity
when B has four elements. Its values at poles are immaterial. -/
def branchQuadratic (B : Finset ℂ) : SphereQuadraticDifferential (univ : Set S) :=
  sphereDifferentialOfCharts (fun z => (branchPolynomial B z)⁻¹) 1

abbrev branchQuadratic_type := Finset ℂ → SphereQuadraticDifferential (univ : Set S)

/-- The index r is two at the designated branch values and one elsewhere. -/
def branchIndex (B : Finset ℂ) (x : S) : ℕ := by
  classical
  exact if x ∈ sphereFinite '' (↑B : Set ℂ) then 2 else 1

abbrev branchIndex_type := Finset ℂ → S → ℕ

def branchQuadratic_properties_type : Prop := by
  classical
  exact
  ∀ (B : Finset ℂ), B.card = 4 →
    sphereQuadraticMeromorphic (branchQuadratic B) ∧
    (∀ p : (univ : Set S), sphereQuadraticOrderAt (branchQuadratic B) p =
      if p.val ∈ sphereFinite '' (↑B : Set ℂ) then (-1 : WithTop ℤ) else 0) ∧
    AnalyticAt ℂ (sphereDifferentialIn .reciprocal (branchQuadratic B)) 0 ∧
    sphereDifferentialIn .reciprocal (branchQuadratic B) 0 = 1 ∧
    0 < sphereQuadraticMeasure (branchQuadratic B) univ ∧
    sphereQuadraticMeasure (branchQuadratic B) univ < ⊤

def branchQuadratic_multiplier_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (B : Finset ℂ), B.card = 4 →
    (∀ x : S, branchIndex B (f.val x) = localDegree f.val x * branchIndex B x) →
    ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ = (d : ℝ) ∧
      sphereQuadraticGermEq (sphereQuadraticPull (U := univ) f.val (branchQuadratic B))
        ⟨fun x => a * (branchQuadratic B).coefficient x⟩

end YeChenII.ClQratioSpec
