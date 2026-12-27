import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactTransform
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_01

noncomputable section
namespace JointAnalysis.AN11
open P102.U4 TopologicalSpace
open scoped Topology

variable {d : ℕ} {Ω : Opens (Space d)}

/-- Open cones in the punctured real frequency space. -/
def IsOpenCone (Γ : Set (Space d)) : Prop :=
  IsOpen Γ ∧ 0 ∉ Γ ∧ ∀ ξ ∈ Γ, ∀ t : ℝ, 0 < t → t • ξ ∈ Γ

/-- The constant at each order is uniform on the entire frequency set. -/
def RapidDecayOn (F : Space d → ℂ) (Γ : Set (Space d)) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ ξ ∈ Γ, ‖F ξ‖ ≤ C * ((1 + ‖ξ‖) ^ N)⁻¹

/-- Pairing with the cutoff times the negative-sign plane wave. -/
def localizedFourier : Expected.localizedFourierType := @Expected.localizedFourierValue

theorem localizedFourier_spec (u : DistributionSpace ℂ Ω) (χ : TestSpace ℂ Ω) :
    ∃ h : IsCompact (relativeSupport (localize u χ)),
      localizedFourier u χ = compactFourier (localize u χ) h := by
  refine ⟨(localize_spec u χ).1, ?_⟩
  funext ξ
  exact (fourierLaplace_localize u χ (WithLp.toLp 2 (fun j => (ξ j : ℂ)))).symm

/-- Smooth wavefront set in ambient coordinates, excluding the zero section. -/
def wavefrontSet (u : DistributionSpace ℂ Ω) : Set (Space d × Space d) :=
  {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧
    ¬ ∃ χ : TestSpace ℂ Ω, (∀ᶠ x in 𝓝 p.1, χ x = 1) ∧
      ∃ Γ : Set (Space d), IsOpenCone Γ ∧ p.2 ∈ Γ ∧
        RapidDecayOn (localizedFourier u χ) Γ}

/-- Complement in Ω of the union of open regions with smooth representatives. -/
def singularSupport (u : DistributionSpace ℂ Ω) : Set (Space d) :=
  (Ω : Set (Space d)) \ {x | ∃ (V : Opens (Space d)) (h : V ≤ Ω), x ∈ V ∧
    ∃ f : SmoothCoefficient ℂ V, restrictDistribution h u = regularDistribution V f.val}

/-- The augmented set used for tensor products in AN11-D03-04. -/
def wavefrontSetZero (u : DistributionSpace ℂ Ω) : Set (Space d × Space d) :=
  wavefrontSet u ∪ (relativeSupport u ×ˢ {0})

end JointAnalysis.AN11
