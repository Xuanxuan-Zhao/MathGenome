import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Annulus
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Params

open Set Filter
open scoped Topology BigOperators

noncomputable section

namespace YeChenII.ClDriftgrowthSpec

open DiskSpec RatdefsSpec ClParamdefsSpec ClSectionSpec ClQuadSpec ClAnnulusdefsSpec

/-- A holomorphic germ of a parameter disk, in any normalized coefficient chart
containing its base point. The total family is used only near zero. -/
def HolomorphicRatDisk_type := {d : ℕ} → (ℂ → Rat d) → Prop

def HolomorphicRatDisk : HolomorphicRatDisk_type := fun {d} g =>
  ∃ (i : CoefficientIndex d) (t : ℂ → rationalChartDomain i),
    AnalyticAt ℂ (fun τ => (t τ).val) 0 ∧
      g =ᶠ[𝓝 0] fun τ => ratInCoefficientChart (g 0).property.1 i (t τ)

/-- Pullback of a vector field in the stored tangent coordinates, used on the
regular locus of the map. -/
def pullVectorField_type := (S → S) → SectionAlong id → SectionAlong id

def pullVectorField : pullVectorField_type :=
  fun F X p => X (F p) / sphereDifferential F p

def ratDisk_tangent_holomorphic_type : Prop :=
  ∀ {d : ℕ} (g : ℂ → Rat d), HolomorphicRatDisk g →
    familyDerivative (fun τ => (g τ).val) 0 ∈ holomorphicSections (g 0).val

/-- The parameter derivative is always taken at the same source point. -/
def annulusIterate_drift_type : Prop :=
  ∀ {d m : ℕ} (g : ℂ → Rat d) {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {multiplier : ℂ},
    HolomorphicRatDisk g →
    IsRotationAnnulusChart (g 0) U m r R φ ψ multiplier →
    IsAnnulusContourRadius (g 0) m φ r R s →
    ∀ N : ℕ, 1 ≤ N → ∀ p ∈ annulusCircle φ s,
      let f := g 0
      let Y : SectionAlong id := fun x =>
        familyDerivative (fun τ => (g τ).val) 0 x / sphereDifferential f.val x
      familyDerivative (fun τ => ratIterate (g τ) (m * N)) 0 p /
          sphereDifferential (ratIterate f (m * N)) p =
        ∑ j ∈ Finset.range (m * N), pullVectorField (ratIterate f j) Y p

def annulusIterate_drift_integral_type : Prop :=
  ∀ {d m : ℕ} (g : ℂ → Rat d) {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {multiplier : ℂ},
    HolomorphicRatDisk g →
    (h : IsRotationAnnulusChart (g 0) U m r R φ ψ multiplier) →
    IsAnnulusContourRadius (g 0) m φ r R s →
    ∀ N : ℕ, 1 ≤ N →
      let f := g 0
      let j₀ : Fin m := ⟨0, h.1.2.1⟩
      let q := annulusCycleQuadratic f φ r R j₀
      let F := ratIterate f (m * N)
      let X := sectionVectorField (fun p =>
        familyDerivative (fun τ => ratIterate (g τ) (m * N)) 0 p /
          sphereDifferential F p)
      ∃ hY : familyDerivative (fun τ => (g τ).val) 0 ∈ holomorphicSections f.val,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * annulusContourIntegral φ s
          (sphereQuadraticContract q X) =
        (N : ℂ) * annulusRotationFunctional f m φ r R s
          ⟨familyDerivative (fun τ => (g τ).val) 0, hY⟩

end YeChenII.ClDriftgrowthSpec
