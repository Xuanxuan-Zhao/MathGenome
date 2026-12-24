import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClCover
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQuad

open Set Function
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.ClLiftSpec

open ClCurveSpec ClQuadSpec
open DiskSpec (S sphereFinite sphereInfty finiteChart infinityChart)
open RatdefsSpec (Rat)

def quarticDifferential (s : Roots) : SphereQuadraticDifferential (univ : Set S) :=
  sphereDifferentialOfCharts (fun z => 1 / quartic s z) 1

abbrev quarticDifferential_type := Roots → SphereQuadraticDifferential (univ : Set S)

def lift_type : Prop :=
  ∀ (s : Roots) (d : ℕ) (_ : 2 ≤ d) (f : Rat d),
    let q := quarticDifferential s
    sphereQuadraticGermEq (sphereQuadraticPull f.val q)
      ⟨fun p => (d : ℂ) * q.coefficient p⟩ →
    let F : ℂ → ℂ := finiteChart ∘ f.val ∘ sphereFinite
    let k : ℂ := (Real.sqrt (d : ℝ) : ℂ)
    ∃ T : Curve s → Curve s,
      holomorphicOn univ T ∧
      (∀ x, projection s (T x) = f.val (projection s x)) ∧
      (∀ x, T (involution s x) = involution s (T x)) ∧
      (∀ p : FinitePatch s, f.val (sphereFinite p.val.1) ≠ sphereInfty →
        let B := deriv F p.val.1 * p.val.2 / k
        B ^ 2 = quartic s (F p.val.1) ∧
          finiteCoordinates s (T (finiteInclusion s p)) = (F p.val.1, B)) ∧
      (∀ (c : Chart s) (a : SphereCoordinate),
        let U := c.chart.target ∩ c.chart.symm ⁻¹'
          (projection s ∘ T) ⁻¹' (sphereCoordinate a).source
        let b : ℂ → ℂ := fun u =>
          (match a with
            | .finite => finiteCoordinates s (T (c.chart.symm u))
            | .reciprocal => reciprocalCoordinates s (T (c.chart.symm u))).2
        AnalyticOnNhd ℂ b U ∧
          ∀ u ∈ U, b u ^ 2 =
            (match a with
              | .finite => quartic s
              | .reciprocal => reciprocalQuartic s)
                (sphereCoordinate a (f.val (projection s (c.chart.symm u))))) ∧
      (∀ p : FinitePatch s, f.val (sphereFinite p.val.1) ∈ (sphereCoordinate .reciprocal).source →
        f.val (sphereFinite p.val.1) ≠ sphereInfty →
        (reciprocalCoordinates s (T (finiteInclusion s p))).2 =
          (deriv F p.val.1 * p.val.2 / k) / F p.val.1 ^ 2) ∧
      (∀ x, f.val (projection s x) = sphereInfty →
        let v := (reciprocalCoordinates s (T x)).2
        v = 1 ∨ v = -1) ∧
      (∀ c e : Chart s,
        EqOn (pullCoefficient (e.chart ∘ T ∘ c.chart.symm) (omega e))
          (fun u => k * omega c u)
          (c.chart.target ∩ c.chart.symm ⁻¹' (T ⁻¹' e.chart.source)))

end YeChenII.ClLiftSpec
