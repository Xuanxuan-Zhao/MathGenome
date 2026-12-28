import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.RegularDomainRiemannManifoldBridge

open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C12.ClassicalRegularDomains.Model

namespace Specs.FourVolumeAnalysis.AN02.RegularDomain

def RegularOnClosureType := ∀ {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  ℕ∞ω → (D : Set (E n)) → (closure D → Y) → Prop

def RegularOnClosureValue : RegularOnClosureType :=
  fun {_ _} _ _ r D f =>
    ∃ (U : Set (E _)) (g : E _ → _), IsOpen U ∧ closure D ⊆ U ∧
      ContDiffOn ℝ r g U ∧ ∀ x : closure D, g x = f x

def shrinkDefining : Prop :=
  ∀ {n : ℕ} {D U : Set (E n)} {ρ : E n → ℝ} {p : E n},
    IsOpen U → p ∈ U → ContDiffOn ℝ 1 ρ U →
    (∀ x ∈ U, x ∈ D ↔ ρ x < 0) →
    (∀ x ∈ U, x ∈ frontier D ↔ ρ x = 0) →
    fderiv ℝ ρ p ≠ 0 → ∃ V ⊆ U, p ∈ V ∧ IsDefiningFunction D V ρ

def classical_iff : Prop :=
  ∀ {d : ℕ} (D : Set (E (d+1))), IsClassicalRegularDomain D ↔
    Bornology.IsBounded D ∧ IsOpen D ∧
    ∀ p ∈ frontier D, ∃ (U : Set (E (d+1))) (ρ : E (d+1) → ℝ),
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 ρ U ∧
      (∀ x ∈ U, x ∈ D ↔ ρ x < 0) ∧
      (∀ x ∈ U, x ∈ frontier D ↔ ρ x = 0) ∧ fderiv ℝ ρ p ≠ 0

def regularDomainInterface : Prop :=
  Specs.D04.C12.RegularDomainRiemannManifoldBridge.regular_domain_interfaceType

end Specs.FourVolumeAnalysis.AN02.RegularDomain
