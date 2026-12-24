import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWinding
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ram

noncomputable section

namespace YeChenII.FourSpec

open Set
open DiskSpec (S disk PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (localDegree criticalSet)
open CoefficientSpec (SphereCoefficient)
open CoefficientLawsSpec (coefficientPull)
open ClOntoSpec (HasContinuousNonvanishingRepresentative)

/-- A continuous nowhere-zero patch of an invariant Julia coefficient determines
four winding singularities, with their local models and ramified inverse images. -/
def four_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (v : SphereCoefficient univ)
    (U : Set S), FieldsSpec.JuliaField hd f v → IsOpen U → U.Nonempty →
    HasContinuousNonvanishingRepresentative v U →
    U ⊆ DynSpec.juliaSet f ∧ DynSpec.juliaSet f = univ ∧
    (∀ V : Set S, IsOpen V → V.Nonempty → (⋃ n : ℕ, ratIterate f n '' V) = univ) ∧
    ∃ (B : Finset S) (k : S → ℤ),
      (∀ x, k x = 0 ∨ k x = 1) ∧
      (∀ x, x ∈ B ↔ k x = 1) ∧
      (∀ (x : S) (a : ℂ → S) (R : ℝ),
        0 < R → a 0 = x → PlaneSphereUnivalentOn (disk 0 R) a →
        ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
          ClWindingSpec.AngularModel
            (coefficientPull (M := .plane) (N := .sphere) a v) 0 s (k x)) ∧
      HasContinuousNonvanishingRepresentative v ((B : Set S)ᶜ) ∧
      (∀ x : S,
        let e : ℤ := (localDegree f.val x : ℤ)
        k x = e * k (f.val x) - 2 * (e - 1)) ∧
      (∀ x : S,
        let r (y : S) : ℚ := 2 / (2 - (k y : ℚ))
        r (f.val x) = (localDegree f.val x : ℚ) * r x) ∧
      (∀ x ∈ criticalSet univ f.val, localDegree f.val x = 2) ∧
      MapsTo f.val (B : Set S) (B : Set S) ∧
      f.val ⁻¹' (B : Set S) = (B : Set S) ∪ criticalSet univ f.val ∧
      Disjoint (B : Set S) (criticalSet univ f.val) ∧
      d * B.card = B.card + 2 * (2 * d - 2) ∧
      B.card = 4 ∧
      ∀ x ∈ criticalSet univ f.val, ∀ n : ℕ, 0 < n → ratIterate f n x ∈ B

end YeChenII.FourSpec
