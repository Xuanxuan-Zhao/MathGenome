import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Annulus
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQuadCalc
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Julia

open Set Filter MeasureTheory
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology ENNReal

noncomputable section

namespace YeChenII.ClNojumpSpec

open DiskSpec RatdefsSpec DynSpec ClRotationSpec ClAnnulusdefsSpec ClQuadSpec

abbrev annulusCurveUnion_type := (m : ℕ) → {d : ℕ} → Rat d → (ℂ → S) → ℝ → Set S

/-- The union of the transported contours of common radius s. -/
def annulusCurveUnion (m : ℕ) {d : ℕ} (f : Rat d) (φ : ℂ → S) (s : ℝ) : Set S :=
  ⋃ j : Fin m, annulusCircle (annulusCycleChart f φ j) s

abbrev annulusSubband_type := (m : ℕ) → {d : ℕ} → Rat d → (ℂ → S) → ℝ → ℝ → Set S

/-- The cyclic union of transported open subannuli. -/
def annulusSubband (m : ℕ) {d : ℕ} (f : Rat d) (φ : ℂ → S) (a b : ℝ) : Set S :=
  ⋃ j : Fin m, annulusCycleChart f φ j '' roundAnnulus a b

/-- Fixed quadratic coefficients almost everywhere give an invariant absolute
measure, provided the total absolute mass is finite. -/
def invariantQuadraticMeasure_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (q : SphereQuadraticDifferential (univ : Set S))
    (ff : ∀ y : (univ : Set S), {x : (univ : Set S) | f.val x.val = y.val}.Finite),
    AEMeasurable (sphereDifferentialIn .finite q) planeArea →
    sphereQuadraticMeasure q univ < ⊤ →
    sphereDifferentialIn .finite (sphereQuadraticPush f.val q ff)
      =ᵐ[planeArea] sphereDifferentialIn .finite q →
    Measure.map f.val (sphereQuadraticMeasure q) = sphereQuadraticMeasure q

/-- The points that enter an interior cyclic subannulus from outside it have
zero invariant mass. -/
def annulusSubband_entry_null_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {rotation : ℂ}, IsRotationAnnulusChart f U m r R φ ψ rotation →
    ∀ {a b : ℝ}, r < a → a < b → b < R →
    ∀ (μ : Measure S), μ univ < ⊤ → Measure.map f.val μ = μ →
      let W := annulusSubband m f φ a b
      μ ((⋃ n : ℕ, ratIterate f n ⁻¹' W) \ W) = 0

/-- Equality of the regular-value pushforward off the contours suffices for
the almost-everywhere invariance used in the measure and trace statements. -/
def annulusQuadratic_aeInvariant_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {rotation : ℂ}, IsRotationAnnulusChart f U m r R φ ψ rotation →
    IsAnnulusContourRadius f m φ r R s →
    ∀ (q : SphereQuadraticDifferential (univ : Set S))
      (ff : ∀ y : (univ : Set S), {x : (univ : Set S) | f.val x.val = y.val}.Finite),
    (∀ p : (univ : Set S), p.val ∉ annulusCurveUnion m f φ s →
      p.val ∉ f.val '' DegreeDefsSpec.criticalSet univ f.val →
      (sphereQuadraticPush f.val q ff).coefficient p = q.coefficient p) →
    sphereDifferentialIn .finite (sphereQuadraticPush f.val q ff)
      =ᵐ[planeArea] sphereDifferentialIn .finite q

/-- For an integrable invariant quadratic differential, every complementary
component meeting the Julia set has zero coefficient. Both annular sides of
each contour have zero coefficient, and hence all extendible side traces
in either coordinate chart coincide. Invariance uses the regular-value
pushforward almost everywhere, so isolated removable fillers are immaterial. -/
def annulusQuadratic_noJump_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {rotation : ℂ}, 2 ≤ d → IsRotationAnnulusChart f U m r R φ ψ rotation →
    IsAnnulusContourRadius f m φ r R s →
    ∀ (q : SphereQuadraticDifferential (univ : Set S))
      (ff : ∀ y : (univ : Set S), {x : (univ : Set S) | f.val x.val = y.val}.Finite),
    let Γ := annulusCurveUnion m f φ s
    sphereQuadraticHolomorphic (sphereDifferentialRestrict q (subset_univ Γᶜ)) →
    sphereQuadraticMeasure q univ < ⊤ →
    sphereDifferentialIn .finite (sphereQuadraticPush f.val q ff)
      =ᵐ[planeArea] sphereDifferentialIn .finite q →
    let a := fun p : S => q.coefficient ⟨p, mem_univ p⟩
    (∀ p ∈ Γᶜ, (connectedComponentIn Γᶜ p ∩ juliaSet f).Nonempty →
      EqOn a 0 (connectedComponentIn Γᶜ p)) ∧
    ∀ j : Fin m,
      let F := annulusCycleChart f φ j
      let L := annulusCircleLeft F r s
      let H := annulusCircleRight F s R
      EqOn a 0 L ∧ EqOn a 0 H ∧
      ∀ (c : SphereCoordinate) (z : ℂ),
        (sphereCoordinate c).symm z ∈ annulusCircle F s →
        ∀ (l h : ℂ),
          Tendsto (sphereDifferentialIn c q) (𝓝[sphereDifferentialDomain c L] z) (𝓝 l) →
          Tendsto (sphereDifferentialIn c q) (𝓝[sphereDifferentialDomain c H] z) (𝓝 h) →
          l = h

end YeChenII.ClNojumpSpec
