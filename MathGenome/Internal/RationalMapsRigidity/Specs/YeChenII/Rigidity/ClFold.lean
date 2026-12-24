import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CoefficientLaws

open Set MeasureTheory Filter

noncomputable section

namespace YeChenII.ClFoldSpec

open DiskSpec GermSpec CoefficientSpec CoefficientLawsSpec RatdefsSpec FieldsSpec

/-- The local conclusion in centered power coordinates. In the branched case
the continuous factor fills in at the center. -/
def FoldConclusion (e : ℕ) (r : ℝ) (ν μ : ℂ → ℂ) : Prop :=
  (∀ ξ : ℂ, ξ ^ e = 1 → ∀ u ∈ disk 0 r, ν (ξ * u) = ξ ^ 2 * ν u) ∧
  e ≤ 2 ∧
  (e = 1 → μ =ᵐ[planeArea.restrict (disk 0 r)] ν) ∧
  (e = 2 → ∃ τ : ℂ → ℂ, ContinuousOn τ (disk 0 (r ^ 2)) ∧
    (∀ t ∈ disk 0 (r ^ 2), τ t ≠ 0) ∧
    (∀ u ∈ disk 0 r, τ (u ^ 2) = ν u) ∧
    μ =ᵐ[planeArea.restrict (disk 0 (r ^ 2) \ {0})] (fun t => (t / (‖t‖ : ℂ)) * τ t))

def fold_in_power_coordinates_type : Prop :=
  ∀ (e : ℕ) (r : ℝ) (ν μ : ℂ → ℂ), 0 < e → 0 < r →
    ContinuousOn ν (disk 0 r) → (∀ u ∈ disk 0 r, ν u ≠ 0) →
    planeBeltramiPull (fun u : ℂ => u ^ e) μ =ᵐ[planeArea.restrict (disk 0 r)] ν →
    FoldConclusion e r ν μ

/-- Apply the fold to any iterate in centered conformal power coordinates.
The two chart inverses pull the same invariant sphere coefficient into the plane. -/
def juliaField_fold_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (v : SphereCoefficient univ),
    JuliaField hd f v →
    ∀ (n : ℕ) (x : S) (r : ℝ) (a b : OpenPartialHomeomorph S ℂ) (ν : ℂ → ℂ),
      let F := ratIterate f n
      let e := degree (M := .sphere) (N := .sphere) F x
      0 < r →
      (∀ p ∈ a.source, ConformalChartAt (M := .sphere) a p) →
      (∀ p ∈ b.source, ConformalChartAt (M := .sphere) b p) →
      x ∈ a.source → F x ∈ b.source → a x = 0 → b (F x) = 0 →
      disk 0 r ⊆ a.target → disk 0 (r ^ e) ⊆ b.target →
      (∀ u ∈ disk 0 r, F (a.symm u) = b.symm (u ^ e)) →
      ContinuousOn ν (disk 0 r) → (∀ u ∈ disk 0 r, ν u ≠ 0) →
      coefficientPull (M := .plane) (N := .sphere) a.symm v
        =ᵐ[planeArea.restrict (disk 0 r)] ν →
      FoldConclusion e r ν (coefficientPull (M := .plane) (N := .sphere) b.symm v)

/-- Start with a representative in any conformal chart at the source. The resulting
inverse coordinates take zero to the two marked points and conjugate the iterate to
the power of its local degree on the given disk. -/
def juliaField_fold_at_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (v : SphereCoefficient univ),
    JuliaField hd f v →
    ∀ (n : ℕ) (x : S) (c : OpenPartialHomeomorph S ℂ) (η : ℂ → ℂ),
      x ∈ c.source →
      (∀ p ∈ c.source, ConformalChartAt (M := .sphere) c p) →
      ContinuousOn η c.target → (∀ z ∈ c.target, η z ≠ 0) →
      coefficientPull (M := .plane) (N := .sphere) c.symm v
        =ᵐ[planeArea.restrict c.target] η →
      let F := ratIterate f n
      let e := degree (M := .sphere) (N := .sphere) F x
      ∃ (r : ℝ) (a b : ℂ → S) (ν : ℂ → ℂ), 0 < r ∧
        a 0 = x ∧ b 0 = F x ∧
        DiskSpec.PlaneSphereUnivalentOn (disk 0 r) a ∧
        DiskSpec.PlaneSphereUnivalentOn (disk 0 (r ^ e)) b ∧
        (∀ u ∈ disk 0 r, F (a u) = b (u ^ e)) ∧
        ContinuousOn ν (disk 0 r) ∧ (∀ u ∈ disk 0 r, ν u ≠ 0) ∧
        coefficientPull (M := .plane) (N := .sphere) a v
          =ᵐ[planeArea.restrict (disk 0 r)] ν ∧
        FoldConclusion e r ν (coefficientPull (M := .plane) (N := .sphere) b v)

/-- The two lifts give the same pushed-forward coefficient. Along a positively
oriented circuit parametrized by angle θ, the line has angle θ / 2 modulo π. -/
def square_fold_example_type : Prop :=
  (∀ z : ℂ, z ≠ 0 →
    beltramiChange (deriv (fun u : ℂ => u ^ 2) z) 1 = z ^ 2 / (‖z ^ 2‖ : ℂ) ∧
    beltramiChange (deriv (fun u : ℂ => u ^ 2) (-z)) 1 = z ^ 2 / (‖z ^ 2‖ : ℂ)) ∧
  (∀ t : ℂ, t ≠ 0 → ∃ z : ℂ, z ≠ 0 ∧ z ^ 2 = t ∧ (-z) ^ 2 = t) ∧
  (∀ θ : ℝ,
    (Circle.exp θ : ℂ) / (‖(Circle.exp θ : ℂ)‖ : ℂ) =
      (Circle.exp (2 * (θ / 2)) : ℂ)) ∧
  (2 * Real.pi) / 2 - 0 / 2 = Real.pi

end YeChenII.ClFoldSpec
