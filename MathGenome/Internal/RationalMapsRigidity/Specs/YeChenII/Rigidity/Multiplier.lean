import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQratio
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWinding

open Set MeasureTheory

noncomputable section

namespace YeChenII.MultiplierSpec

open DiskSpec CoefficientSpec CoefficientLawsSpec RatdefsSpec FieldsSpec
open ClQuadSpec ClQratioSpec ClWindingSpec ClOntoSpec

/-- The phase of the quadratic coefficient obeys the Beltrami pullback law. -/
def quadraticPhase_pullValue_type : Prop :=
  ∀ (D φ : ℂ),
    quadraticPhase (fun _ => φ * D ^ 2) 0 =
      beltramiPullValue D (quadraticPhase (fun _ => φ) 0)

def rat_exists_fixed_point_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), ∃ x : S, f.val x = x

/-- A meromorphic multiplier induces its conjugate phase on the line coefficient. -/
def branchQuadratic_phase_pull_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (B : Finset ℂ) (a : ℂ), B.card = 4 → a ≠ 0 →
    sphereQuadraticGermEq (sphereQuadraticPull (U := univ) f.val (branchQuadratic B))
      ⟨fun x => a * (branchQuadratic B).coefficient x⟩ →
    sphereBeltramiPull f.val (sphereQuadraticPhase (branchQuadratic B))
      =ᵐ[sphericalArea] fun x => (star a / (‖a‖ : ℂ)) * sphereQuadraticPhase (branchQuadratic B) x

/-- In the affine coordinate the winding-one points are exactly B, and the point
at infinity has winding zero. This uses the centered-chart model of cl_winding. -/
def IsWindingSet (B : Finset ℂ) (v : SphereCoefficient univ) : Prop := by
  classical
  exact ∀ (x : S) (b : ℂ → S) (R : ℝ),
    0 < R → b 0 = x → PlaneSphereUnivalentOn (disk 0 R) b →
    ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
      AngularModel (coefficientPull (M := .plane) (N := .sphere) b v) 0 s
        (if x ∈ sphereFinite '' (↑B : Set ℂ) then 1 else 0)

/-- The quotient by the phase extends across all four poles and is a nonzero
constant. The meromorphic differential has positive multiplier equal to the degree. -/
def cl_multiplier_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (v : SphereCoefficient univ)
    (U : Set S) (B : Finset ℂ),
    JuliaField hd f v → IsOpen U → U.Nonempty →
    HasContinuousNonvanishingRepresentative v U → B.card = 4 → IsWindingSet B v →
    ∃ (a : ℂ) (H : S → ℂ),
      a ≠ 0 ∧ ‖a‖ = (d : ℝ) ∧
      sphereQuadraticGermEq (sphereQuadraticPull (U := univ) f.val (branchQuadratic B))
        ⟨fun x => a * (branchQuadratic B).coefficient x⟩ ∧
      Continuous H ∧ (∀ x, H x ≠ 0) ∧
      (H =ᵐ[sphericalArea] fun x => v x / sphereQuadraticPhase (branchQuadratic B) x) ∧
      (∀ x, H x = (star a / (‖a‖ : ℂ)) * H (f.val x)) ∧
      a = (d : ℂ) ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, H x = c

end YeChenII.MultiplierSpec
