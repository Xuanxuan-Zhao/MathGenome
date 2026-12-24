import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClParamdefs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section

open Set Filter Metric
open scoped Topology Interval

namespace YeChenII.ClMultiSpec

open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn)
open DiskSpec (S)
open D12Complex (SphereCoordinate sphereCoordinate)

def parameterHolomorphicLimit_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {f : ℕ → ParameterSpace n → ℂ}
    {g : ParameterSpace n → ℂ}, IsOpen U →
    (∀ᶠ j in atTop, DifferentiableOn ℂ (f j) U) →
    TendstoLocallyUniformlyOn f g atTop U →
    DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun j => fderiv ℂ (f j)) (fderiv ℂ g) atTop U

def parameterSphereHolomorphicLimit_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {f : ℕ → ParameterSpace n → S}
    {g : ParameterSpace n → S}, IsOpen U →
    (∀ j, ParameterSphereHolomorphicOn U (f j)) →
    (∀ K ⊆ U, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, ∀ t ∈ K, D12Complex.Chordal.chordal (f j t) (g t) < ε) →
    ParameterSphereHolomorphicOn U g ∧
      ∀ t ∈ U, ∀ c : SphereCoordinate, g t ∈ (sphereCoordinate c).source →
        ∃ r > 0, ball t r ⊆ U ∧ MapsTo g (ball t r) (sphereCoordinate c).source ∧
          (∀ᶠ j in atTop, MapsTo (f j) (ball t r) (sphereCoordinate c).source) ∧
          TendstoLocallyUniformlyOn
            (fun j => fderiv ℂ (sphereCoordinate c ∘ f j))
            (fderiv ℂ (sphereCoordinate c ∘ g)) atTop (ball t r)

def parameterIntervalIntegral_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {a b : ℝ}
    {F : ParameterSpace n → ℝ → ℂ}, IsOpen U →
    ContinuousOn (fun p : ParameterSpace n × ℝ => F p.1 p.2) (U ×ˢ uIcc a b) →
    (∀ s ∈ uIcc a b, DifferentiableOn ℂ (fun t => F t s) U) →
    DifferentiableOn ℂ (fun t => ∫ s in a..b, F t s) U

def parameterContourIntegral_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {a b : ℝ} {γ : ℝ → ℂ}
    {F : ParameterSpace n → ℂ → ℂ}, IsOpen U →
    ContinuousOn γ (uIcc a b) → ContinuousOn (deriv γ) (uIcc a b) →
    ContinuousOn (fun p : ParameterSpace n × ℂ => F p.1 p.2) (U ×ˢ (γ '' uIcc a b)) →
    (∀ z ∈ γ '' uIcc a b, DifferentiableOn ℂ (fun t => F t z) U) →
    DifferentiableOn ℂ (fun t => ∫ s in a..b, F t (γ s) * deriv γ s) U

def parameterIdentity_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {f g : ParameterSpace n → ℂ}
    {t : ParameterSpace n}, IsOpen U → IsPreconnected U → t ∈ U →
    DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
    f =ᶠ[𝓝 t] g → EqOn f g U

def parameterSphereIdentity_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {f g : ParameterSpace n → S}
    {t : ParameterSpace n}, IsPreconnected U → t ∈ U →
    ParameterSphereHolomorphicOn U f → ParameterSphereHolomorphicOn U g →
    f =ᶠ[𝓝 t] g → EqOn f g U

def parameterMaximum_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {f : ParameterSpace n → ℂ}
    {t : ParameterSpace n}, IsOpen U → IsPreconnected U → t ∈ U →
    DifferentiableOn ℂ f U → IsMaxOn (norm ∘ f) U t → EqOn f (fun _ => f t) U

end YeChenII.ClMultiSpec
