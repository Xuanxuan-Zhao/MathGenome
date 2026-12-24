import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.Marty
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.HolomorphicCompactness

noncomputable section

open D12Complex Filter Set
open D12Complex.SphericalLimits D12Complex.SphericalCompleteness

namespace Specs.YeChenExp.Normal

abbrev NormalOn_type := Set ℂ → Set (ℂ → ℂ) → Prop

/-- Normality in the spherical metric for a family represented by finite maps.
Use the canonical spherical normality predicate on a plane domain. -/
def NormalOn : NormalOn_type := fun U 𝓕 =>
  SphericallyNormal U ((fun f => sphereFinite ∘ f) '' 𝓕)

def normal_iff_sphericalDeriv_bounded_type : Prop :=
  ∀ (U : Set ℂ) (𝓕 : Set (ℂ → ℂ)), IsDomain U →
    (∀ f ∈ 𝓕, HolomorphicOn U f) →
    (NormalOn U 𝓕 ↔ ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      ∃ M : ℝ, ∀ f ∈ 𝓕, ∀ z ∈ K,
        Base.sphericalLineElement (f z) (deriv f z) ≤ M)

def normal_iff_locally_normal_type : Prop :=
  ∀ (U : Set ℂ) (𝓕 : Set (ℂ → ℂ)), IsDomain U →
    (∀ f ∈ 𝓕, HolomorphicOn U f) →
    (NormalOn U 𝓕 ↔ ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧
      Base.disk z r ⊆ U ∧ NormalOn (Base.disk z r) 𝓕)

def normal_of_omits_two_type : Prop :=
  ∀ (U : Set ℂ) (𝓕 : Set (ℂ → ℂ)) (a b : ℂ), IsDomain U → a ≠ b →
    (∀ f ∈ 𝓕, HolomorphicOn U f) →
    (∀ f ∈ 𝓕, ∀ z ∈ U, f z ≠ a ∧ f z ≠ b) →
    NormalOn U 𝓕

def normal_of_locally_bounded_type : Prop :=
  ∀ (U : Set ℂ) (𝓕 : Set (ℂ → ℂ)), IsDomain U →
    (∀ f ∈ 𝓕, HolomorphicOn U f) →
    Specs.D12Complex.Ch11.HolomorphicCompactness.LocallyBounded_value U 𝓕 →
    NormalOn U 𝓕

def finite_spherical_limit_type : Prop :=
  ∀ (U : Set ℂ) (f : ℕ → ℂ → ℂ) (F : ℂ → Base.Sphere),
    IsDomain U → (∀ n, HolomorphicOn U (f n)) →
    SphericalLocallyUniformOn (fun n => sphereFinite ∘ f n) F U →
    ((∀ z ∈ U, F z ≠ sphereInfty) ∧
      HolomorphicOn U (scalarFinitePart F) ∧
      TendstoLocallyUniformlyOn f (scalarFinitePart F) atTop U) ∨
      EqOn F (fun _ => sphereInfty) U

def normal_subsequence_type : Prop :=
  ∀ (U : Set ℂ) (𝓕 : Set (ℂ → ℂ)), IsDomain U →
    (∀ f ∈ 𝓕, HolomorphicOn U f) → NormalOn U 𝓕 →
    ∀ f : ℕ → ℂ → ℂ, (∀ n, f n ∈ 𝓕) →
    ∃ (φ : ℕ → ℕ) (F : ℂ → Base.Sphere), StrictMono φ ∧
      SphericalLocallyUniformOn (fun n => sphereFinite ∘ f (φ n)) F U ∧
      (((∀ z ∈ U, F z ≠ sphereInfty) ∧
        HolomorphicOn U (scalarFinitePart F) ∧
        TendstoLocallyUniformlyOn (f ∘ φ) (scalarFinitePart F) atTop U) ∨
        EqOn F (fun _ => sphereInfty) U)

/-- A finite value omitted throughout the sequence remains omitted in a
spherical limit unless the limit equals that omitted value everywhere. -/
def spherical_limit_omits_type : Prop :=
  ∀ (U : Set ℂ) (f : ℕ → ℂ → ℂ) (F : ℂ → Base.Sphere) (a : ℂ),
    IsDomain U → (∀ n, HolomorphicOn U (f n)) →
    SphericalLocallyUniformOn (fun n => sphereFinite ∘ f n) F U →
    (∀ n z, z ∈ U → f n z ≠ a) →
    (∀ z ∈ U, F z ≠ sphereFinite a) ∨ EqOn F (fun _ => sphereFinite a) U

end Specs.YeChenExp.Normal
