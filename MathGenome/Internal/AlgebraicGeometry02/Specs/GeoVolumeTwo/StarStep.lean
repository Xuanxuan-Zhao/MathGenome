import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ConeDual

noncomputable section
namespace GeoVolumeTwo.Toric
variable {N : Type*} [AddCommGroup N]

def coneOver (w : N) (F : Set (RealSpace N)) : Set (RealSpace N) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ F, x = t • toReal N w + y}

/-- Include the joins with all faces away from the center. -/
def starSubdivision (Δ : Set (Set (RealSpace N))) (w : N) :
    Set (Set (RealSpace N)) :=
  {C | (C ∈ Δ ∧ toReal N w ∉ C) ∨
    ∃ F ∈ Δ, toReal N w ∉ F ∧ (∃ S ∈ Δ, toReal N w ∈ S ∧ F ⊆ S) ∧
      C = coneOver w F}

def coneDim (S : Set (RealSpace N)) := Module.finrank ℝ (Submodule.span ℝ S)

/-- R is the set of original centers still to process. -/
inductive StarRun : Set (Set (RealSpace N)) → Set (Set (RealSpace N)) →
    Set (Set (RealSpace N)) → Prop
  | done (Δ) : StarRun ∅ Δ Δ
  | step {R Δ Γ τ w} (pending : τ ∈ R)
      (largest : ∀ S ∈ R, coneDim S ≤ coneDim τ)
      (present : τ ∈ Δ) (prim : Primitive w) (inside : toReal N w ∈ relint τ)
      (tail : StarRun (R \ {τ}) (starSubdivision Δ w) Γ) : StarRun R Δ Γ

end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.StarStepSpec
open Toric
universe u

def single : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}, IsFan Δ →
  ∀ {τ}, τ ∈ Δ → ∀ {w : N}, Primitive w → toReal N w ∈ relint τ →
  let Γ := starSubdivision Δ w
  IsFan Γ ∧ Subdivides Γ Δ ∧ support Γ = support Δ ∧
  (∀ S ∈ Δ, toReal N w ∈ S ↔ τ ⊆ S) ∧
  ∀ C, C ∈ Γ ↔ (C ∈ Δ ∧ toReal N w ∉ C) ∨
    ∃ S ∈ Δ, τ ⊆ S ∧ ∃ F, FacetOf F S ∧ toReal N w ∉ F ∧ FaceOf C (coneOver w F)

def simplicialize : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}, IsFan Δ →
  ∃ Γ, StarRun {S ∈ Δ | ¬ Simplicial S} Δ Γ ∧ IsFan Γ ∧ Subdivides Γ Δ ∧
    support Γ = support Δ ∧ (∀ C ∈ Γ, Simplicial C) ∧
    ∀ S ∈ Δ, Simplicial S → S ∈ Γ
end GeoVolumeTwo.StarStepSpec
