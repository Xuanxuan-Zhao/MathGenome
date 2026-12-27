import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.StripUpper
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.StripLower
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_03

noncomputable section
open Specs.AN06.Fourier Specs.FourierAN06.Scales Filter Topology Bornology
open scoped ENNReal
namespace JointAnalysis.AN11.C06_05

abbrev DistSpace (d : ℕ) := Tempered.Distribution d

/-- The same selector is used at all three indices. True selects Triebel–Lizorkin. -/
def scale {d : ℕ} (r : InhomogeneousResolution d) (f : Bool) (s p q : ℝ) :=
  if f then inhomogeneousTriebelLizorkinNorm r s (ENNReal.ofReal p) (ENNReal.ofReal q)
  else inhomogeneousBesovNorm r s (ENNReal.ofReal p) (ENNReal.ofReal q)

/-- A Banach realization of the entire finite locus with its prescribed norm. -/
structure Endpoint {V : Type} [AddCommGroup V] [Module ℂ V] (N : V → ℝ≥0∞) where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℂ E]
  [complete : CompleteSpace E]
  incl : E →ₗ[ℂ] V
  inj : Function.Injective incl
  norm_eq : ∀ x, ‖x‖ₑ = N (incl x)
  onto : ∀ v, N v < ∞ → ∃ x, incl x = v

attribute [instance] Endpoint.group Endpoint.space Endpoint.complete

def interpolationType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d) (f : Bool)
    (θ s₀ s₁ p₀ p₁ q₀ q₁ p q : ℝ),
    0 < θ → θ < 1 → 1 < p₀ → 1 < p₁ → 1 < q₀ → 1 < q₁ →
    1/p = (1-θ)/p₀ + θ/p₁ → 1/q = (1-θ)/q₀ + θ/q₁ →
    let N₀ := scale r f s₀ p₀ q₀
    let N₁ := scale r f s₁ p₁ q₁
    let N := scale r f ((1-θ)*s₀+θ*s₁) p q
    Nonempty (Endpoint N₀) ∧ Nonempty (Endpoint N₁) ∧
    ∀ (X : Endpoint N₀) (Y : Endpoint N₁),
      ∃ C : RealCouple ℂ (DistSpace d) X.E Y.E, C.left = X.incl ∧ C.right = Y.incl ∧
        C.complexSpace θ = {T | N T < ∞} ∧
        ∃ K : ℝ, 0 < K ∧ ∀ x : C.complexSpace θ,
          (N x.val).toReal ≤ C.complexNorm θ x ∧ C.complexNorm θ x ≤ K * (N x.val).toReal

/-- Vanishing strips attain each value arbitrarily close to the unrestricted infimum. -/
def vanishingType : Prop :=
  ∀ {V X Y : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : RealCouple ℂ V X Y) (θ : ℝ), 0 < θ → θ < 1 →
    ∀ x : C.complexSpace θ, ∀ ε : ℝ, 0 < ε →
      ∃ F : C.Strip, C.sumValue (F.map θ) = x.val ∧
        Tendsto F.trace₀ (cobounded ℝ) (𝓝 0) ∧ Tendsto F.trace₁ (cobounded ℝ) (𝓝 0) ∧
        C.boundaryNorm F < C.complexNorm θ x + ε

end JointAnalysis.AN11.C06_05
