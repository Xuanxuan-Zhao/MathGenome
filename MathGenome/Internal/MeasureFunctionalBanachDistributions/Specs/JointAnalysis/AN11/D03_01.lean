import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CompactTransform

noncomputable section
namespace JointAnalysis.AN11.Expected
open P102.U4 TopologicalSpace
open scoped Topology

def IsOpenConeType := {d : ℕ} → Set (Space d) → Prop

def IsOpenConeValue : IsOpenConeType := fun Γ =>
  IsOpen Γ ∧ 0 ∉ Γ ∧ ∀ ξ ∈ Γ, ∀ t : ℝ, 0 < t → t • ξ ∈ Γ

def RapidDecayOnType := {d : ℕ} → (Space d → ℂ) → Set (Space d) → Prop

/-- Also applies to closed sets of directions in the cutoff lemma. -/
def RapidDecayOnValue : RapidDecayOnType := fun F Γ =>
  ∀ N : ℕ, ∃ C : ℝ, ∀ ξ ∈ Γ, ‖F ξ‖ ≤ C * ((1 + ‖ξ‖) ^ N)⁻¹

def localizedFourierType := {d : ℕ} → {Ω : Opens (Space d)} →
  DistributionSpace ℂ Ω → TestSpace ℂ Ω → Space d → ℂ

def localizedFourierValue : localizedFourierType := fun u χ ξ =>
  let e := planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
  u (coefficientTestProduct ⟨e.val, e.property.1.mono (Set.subset_univ _)⟩ χ)

def localizedFourier_spec : Prop :=
  ∀ {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω) (χ : TestSpace ℂ Ω),
    ∃ h : IsCompact (relativeSupport (localizeValue u χ)),
      localizedFourierValue u χ = compactFourierValue (localizeValue u χ) h

def wavefrontSetType := {d : ℕ} → {Ω : Opens (Space d)} →
  DistributionSpace ℂ Ω → Set (Space d × Space d)

def wavefrontSetValue : wavefrontSetType := fun {d} {Ω} u =>
  {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧
    ¬ ∃ χ : TestSpace ℂ Ω, (∀ᶠ x in 𝓝 p.1, χ x = 1) ∧
      ∃ Γ : Set (Space d), IsOpenConeValue Γ ∧ p.2 ∈ Γ ∧
        RapidDecayOnValue (localizedFourierValue u χ) Γ}

def singularSupportType := {d : ℕ} → {Ω : Opens (Space d)} →
  DistributionSpace ℂ Ω → Set (Space d)

def singularSupportValue : singularSupportType := fun {d} {Ω} u =>
  (Ω : Set (Space d)) \ {x | ∃ (V : Opens (Space d)) (h : V ≤ Ω), x ∈ V ∧
    ∃ f : SmoothCoefficient ℂ V, restrictDistribution h u = regularDistribution V f.val}

def wavefrontSetZeroType := wavefrontSetType

def wavefrontSetZeroValue : wavefrontSetZeroType := fun u =>
  wavefrontSetValue u ∪ (relativeSupport u ×ˢ {0})

end JointAnalysis.AN11.Expected
