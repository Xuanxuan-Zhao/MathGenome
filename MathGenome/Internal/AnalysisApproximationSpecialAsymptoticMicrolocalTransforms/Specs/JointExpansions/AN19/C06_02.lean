import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProjectedFlow

open TopologicalSpace Set
namespace JointExpansions.AN19.Propagation.Expected
open RealPrincipal.Geometry ProjectedFlow

def propagation : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {P : Kernel U} {p : Phase n → ℝ},
    IsProperPsi m P → IsClassicalPsi m P →
    RealHomogeneousOn (puncturedChart U) m p →
    (∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ c, Change.PrincipalAt P m x ξ c ↔ c = (p (x,ξ) : ℂ)) →
    ∀ A, LocalMapping.DualAction P A → ∀ (u : DistributionSpace U)
      (γ : ℝ → Phase n) (a b : ℝ), BicharacteristicSegment U p γ a b →
    (∀ t ∈ Icc a b, NonradialAt p (γ t)) →
    (∀ s : ℝ, (∀ t ∈ Icc a b, γ t ∉ sobolevWavefrontSet (s-m+1) (A u)) →
      (∃ t ∈ Icc a b, γ t ∉ sobolevWavefrontSet s u) →
      ∀ t ∈ Icc a b, γ t ∉ sobolevWavefrontSet s u) ∧
    ((∀ t ∈ Icc a b, γ t ∉ smoothWavefrontSet (A u)) →
      (∃ t ∈ Icc a b, γ t ∉ smoothWavefrontSet u) →
      ∀ t ∈ Icc a b, γ t ∉ smoothWavefrontSet u)

def elliptic : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {P : Kernel U}, IsProperPsi m P →
    ∀ A, LocalMapping.DualAction P A → ∀ (u : DistributionSpace U) (s : ℝ)
      (z : Phase n) (c : ℂ), z ∈ puncturedChart U →
    Change.PrincipalAt P m z.1 z.2 c → c ≠ 0 →
    (z ∉ sobolevWavefrontSet s u ↔ z ∉ sobolevWavefrontSet (s-m) (A u))

end JointExpansions.AN19.Propagation.Expected
