import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StarStep
import Mathlib.Data.Set.Card

noncomputable section
namespace GeoVolumeTwo.Toric
variable {N : Type*} [AddCommGroup N]

def maximalCones (Δ : Set (Set (RealSpace N))) :=
  {S ∈ Δ | ∀ T ∈ Δ, S ⊆ T → T = S}

def maxIndex (Δ : Set (Set (RealSpace N))) :=
  sSup (multiplicity '' maximalCones Δ)

def peakCones (Δ : Set (Set (RealSpace N))) :=
  {S ∈ maximalCones Δ | multiplicity S = maxIndex Δ}

def indexMeasure (Δ : Set (Set (RealSpace N))) : ℕ × ℕ :=
  (maxIndex Δ, (peakCones Δ).ncard)

def replacement (S : Set (RealSpace N)) (w v : N) :=
  coneOver w (S ∩ (Submodule.span ℝ (toReal N '' (primitiveRays S \ {v})) : Set _))

/-- The primitive point itself represents a nonzero class. Coefficients
outside the indicated support are zero. -/
def IndexCenter (Δ : Set (Set (RealSpace N))) (τ : Set (RealSpace N))
    (w : N) (I : Finset N) (a : N → ℝ) : Prop :=
  τ ∈ Δ ∧ Primitive w ∧ toReal N w ∈ relint τ ∧
  (∃ S ∈ peakCones Δ, τ ⊆ S ∧ w ∉ Submodule.span ℤ (primitiveRays S)) ∧
  (I : Set N) = primitiveRays τ ∧ (∀ v ∈ I, 0 < a v ∧ a v < 1) ∧
  toReal N w = ∑ v ∈ I, a v • toReal N v ∧
  ∀ S ∈ Δ, τ ⊆ S → (I : Set N) ⊆ primitiveRays S ∧ ¬ Regular S

def IndexStep (Δ : Set (Set (RealSpace N))) (w : N) : Prop :=
  let Γ := starSubdivision Δ w
  IsFan Δ ∧ (∀ S ∈ Δ, Simplicial S) ∧
  IsFan Γ ∧ (∀ S ∈ Γ, Simplicial S) ∧
  Prod.Lex (· < ·) (· < ·) (indexMeasure Γ) (indexMeasure Δ) ∧
  ∃ τ I a, IndexCenter Δ τ w I a ∧
    (∀ S ∈ maximalCones Δ, τ ⊆ S → ∀ v ∈ I,
      replacement S w v ∈ maximalCones Γ ∧
      (multiplicity (replacement S w v) : ℝ) = a v * multiplicity S ∧
      0 < multiplicity (replacement S w v) ∧ multiplicity (replacement S w v) < multiplicity S) ∧
    ∀ C, C ∈ maximalCones Γ ↔ (C ∈ maximalCones Δ ∧ toReal N w ∉ C) ∨
      ∃ S ∈ maximalCones Δ, τ ⊆ S ∧ ∃ v ∈ I, C = replacement S w v

inductive IndexRun : Set (Set (RealSpace N)) → List N → Set (Set (RealSpace N)) → Prop
  | done (Δ) : IndexRun Δ [] Δ
  | step {Δ w ws Γ} (drop : IndexStep Δ w)
      (tail : IndexRun (starSubdivision Δ w) ws Γ) : IndexRun Δ (w :: ws) Γ
end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.IndexDropSpec
open Toric
universe u

def indices : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {S : Set (RealSpace N)}, Simplicial S →
    0 < multiplicity S ∧ (multiplicity S = 1 ↔ Regular S) ∧
    ∀ F, FaceOf F S → multiplicity F ∣ multiplicity S

def decrease : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}, IsFan Δ →
    (∀ S ∈ Δ, Simplicial S) → (∃ S ∈ Δ, 1 < multiplicity S) →
    ∃ w, IndexStep Δ w

def terminate : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}, IsFan Δ →
    (∀ S ∈ Δ, Simplicial S) →
    ∃ ws Γ, IndexRun Δ ws Γ ∧ IsFan Γ ∧ Subdivides Γ Δ ∧ support Γ = support Δ ∧
      (∀ S ∈ Γ, Regular S) ∧ (∀ S ∈ Δ, Regular S → S ∈ Γ) ∧
      ((∀ S ∈ Δ, Regular S) → ws = [])
end GeoVolumeTwo.IndexDropSpec
