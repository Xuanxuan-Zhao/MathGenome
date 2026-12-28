import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch06.DiskAutomorphisms

namespace FourVolumeAnalysis.AN04.C04_02
open D12Complex Metric Set

local notation "𝔻" => ball (0 : ℂ) 1

def schwarzSpec : Prop :=
  ∀ f : ℂ → ℂ, HolomorphicOn 𝔻 f → MapsTo f 𝔻 𝔻 → f 0 = 0 →
    (∀ z ∈ 𝔻, ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 ∧
    (∀ z ∈ 𝔻, z ≠ 0 → (‖f z‖ = ‖z‖ ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun w => c * w) 𝔻)) ∧
    (‖deriv f 0‖ = 1 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun w => c * w) 𝔻)

def rotationsSpec : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 →
    HolomorphicOn 𝔻 (fun z => c * z) ∧ MapsTo (fun z => c * z) 𝔻 𝔻 ∧
    c * 0 = 0 ∧ (∀ z ∈ 𝔻, ‖c * z‖ = ‖z‖) ∧ ‖deriv (fun z : ℂ => c * z) 0‖ = 1

def diskPhiSpec : Prop :=
  ∀ a ∈ 𝔻, (∀ z ∈ 𝔻, 1 - star a * z ≠ 0) ∧
    BiholomorphicPair 𝔻 𝔻 (DiskPhi a) (DiskPhi (-a))

def automorphismsSpec : Prop :=
  ∀ f : ℂ → ℂ, IsBiholomorphism 𝔻 𝔻 f ↔
    ∃ a ∈ 𝔻, ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z => c * DiskPhi a z) 𝔻

def schwarzPickSpec : Prop :=
  ∀ f : ℂ → ℂ, HolomorphicOn 𝔻 f → MapsTo f 𝔻 𝔻 → ∀ a ∈ 𝔻,
    (∀ z ∈ 𝔻, ‖DiskPhi (f a) (f z)‖ ≤ ‖DiskPhi a z‖) ∧
    ‖deriv f a‖ / (1 - ‖f a‖ ^ 2) ≤ 1 / (1 - ‖a‖ ^ 2) ∧
    (∀ z ∈ 𝔻, z ≠ a → (‖DiskPhi (f a) (f z)‖ = ‖DiskPhi a z‖ ↔
      IsBiholomorphism 𝔻 𝔻 f)) ∧
    (‖deriv f a‖ / (1 - ‖f a‖ ^ 2) = 1 / (1 - ‖a‖ ^ 2) ↔
      IsBiholomorphism 𝔻 𝔻 f)

def automorphismEqualitiesSpec : Prop :=
  ∀ f : ℂ → ℂ, IsBiholomorphism 𝔻 𝔻 f → ∀ a ∈ 𝔻,
    (∀ z ∈ 𝔻, ‖DiskPhi (f a) (f z)‖ = ‖DiskPhi a z‖) ∧
    ‖deriv f a‖ / (1 - ‖f a‖ ^ 2) = 1 / (1 - ‖a‖ ^ 2)

end FourVolumeAnalysis.AN04.C04_02
