import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Transition

open Filter MeasureTheory Set
open scoped Topology

namespace YeChenII.QcIntegrationSpec

open DiskSpec CoefficientSpec QcSpec TransitionSpec QcPassSpec

/-- A normalized orientation-preserving homeomorphic solution in conformal charts. -/
def NormalizedBeltramiSolution (p q : Fin 3 → S) (β : SphereCoefficient univ)
    (H : S ≃ₜ S) : Prop :=
  NormalizedOnTriples p q H ∧ OrientationSpec.OrientationPreserving H ∧
    SphereWeakBeltrami univ β H

def normalized_beltrami_type : Prop :=
  ∀ (k : ℝ) (p q : Fin 3 → S) (β : SphereCoefficient univ),
    k < 1 → Function.Injective p → Function.Injective q →
    (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) →
    ∃! H : S ≃ₜ S, NormalizedBeltramiSolution p q β H

def normalized_beltrami_sphere_transition_type : Prop :=
  ∀ (k : ℝ) (p q : Fin 3 → S) (β : SphereCoefficient univ) (H : S ≃ₜ S),
    k < 1 → (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) → NormalizedBeltramiSolution p q β H →
    ∀ (U : Set S) (g : S → S),
      SphereWeakBeltrami U (restrictCoefficient β U) g →
      SphereHolomorphicOn (H '' U) (g ∘ H.symm)

def normalized_beltrami_plane_transition_type : Prop :=
  ∀ (k : ℝ) (p q : Fin 3 → S) (β : SphereCoefficient univ) (H : S ≃ₜ S),
    k < 1 → (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) → NormalizedBeltramiSolution p q β H →
    ∀ (U : Set S) (g : S → ℂ), ContinuousOn g U →
      SpherePlaneWeakBeltrami U (restrictCoefficient β U) g →
      SpherePlaneHolomorphicOn (H '' U) (g ∘ H.symm)

/-- Simultaneous subsequence selection and homeomorphicity of any uniform
limit of the maps or of the inverses. -/
def normalized_beltrami_compactness_type : Prop :=
  ∀ (k : ℝ) (p q : Fin 3 → S) (β : ℕ → SphereCoefficient univ) (H : ℕ → S ≃ₜ S),
    k < 1 → (∀ n, ∀ᵐ x ∂sphericalArea, ‖β n x‖ ≤ k) →
    (∀ n, NormalizedBeltramiSolution p q (β n) (H n)) →
    (∃ (σ : ℕ → ℕ) (L : S ≃ₜ S), StrictMono σ ∧
      UniformSphereLimit (fun n => H (σ n)) L ∧
      UniformSphereLimit (fun n => (H (σ n)).symm) L.symm) ∧
    (∀ F : S → S, UniformSphereLimit (fun n => H n) F →
      ∃ L : S ≃ₜ S, (⇑L : S → S) = F) ∧
    (∀ G : S → S, UniformSphereLimit (fun n => (H n).symm) G →
      ∃ L : S ≃ₜ S, (⇑L : S → S) = G)

def normalized_beltrami_continuity_type : Prop :=
  ∀ (k : ℝ) (p q : Fin 3 → S) (β : ℕ → SphereCoefficient univ)
    (β₀ : SphereCoefficient univ) (H : ℕ → S ≃ₜ S),
    k < 1 → (∀ n, ∀ᵐ x ∂sphericalArea, ‖β n x‖ ≤ k) →
    TendstoInMeasure sphericalArea (fun n x => β n x) atTop (fun x => β₀ x) →
    (∀ n, NormalizedBeltramiSolution p q (β n) (H n)) →
    ∃ L : S ≃ₜ S, NormalizedBeltramiSolution p q β₀ L ∧
      UniformSphereLimit (fun n => H n) L ∧
      UniformSphereLimit (fun n => (H n).symm) L.symm

end YeChenII.QcIntegrationSpec
