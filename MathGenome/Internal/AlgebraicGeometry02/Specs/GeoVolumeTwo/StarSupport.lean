import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StarStep

noncomputable section
namespace GeoVolumeTwo.Toric
variable {N : Type*} [AddCommGroup N]

def starHeight (Δ : Set (Set (RealSpace N))) (w : N) (x : RealSpace N) : ℝ :=
  sSup (insert 0 {t : ℝ | 0 ≤ t ∧ ∃ S ∈ Δ, toReal N w ∈ S ∧ x - t • toReal N w ∈ S})

def facetForms (S : Set (RealSpace N)) (w : N) : Set (RealDual N) :=
  {m ∈ dualCone S | 0 < m (toReal N w) ∧ FacetOf {x ∈ S | m x = 0} S}

/-- On each original cone the function is the lower envelope of integral
linear forms, one touching exactly along each cone of the refinement. -/
def IntegralSupport (Δ Γ : Set (Set (RealSpace N))) (f : RealSpace N → ℝ) : Prop :=
  ∀ S ∈ Δ, ∀ C ∈ Γ, C ⊆ S → ∃ m : Character N, ∀ x ∈ S,
    f x ≤ extendCharacter N m x ∧ (f x = extendCharacter N m x ↔ x ∈ C)

inductive StarSequence (Δ : Set (Set (RealSpace N))) : Set (Set (RealSpace N)) → Prop
  | refl : StarSequence Δ Δ
  | next {Γ τ w} (prev : StarSequence Δ Γ) (present : τ ∈ Γ)
      (prim : Primitive w) (inside : toReal N w ∈ relint τ) :
      StarSequence Δ (starSubdivision Γ w)

end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.StarSupportSpec
open Toric
universe u

def height : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}, IsFan Δ →
  ∀ {w : N}, Primitive w → ∀ S ∈ Δ, ∀ x ∈ S,
  (toReal N w ∉ S → starHeight Δ w x = 0) ∧
  (toReal N w ∈ S →
    IsGreatest {t : ℝ | 0 ≤ t ∧ x - t • toReal N w ∈ S} (starHeight Δ w x) ∧
    IsLeast ((fun m : RealDual N => m x / m (toReal N w)) '' facetForms S w)
      (starHeight Δ w x) ∧
    ∀ m ∈ facetForms S w, starHeight Δ w x = m x / m (toReal N w) ↔
      x ∈ coneOver w {y ∈ S | m y = 0})

def integral : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}, IsFan Δ →
  ∀ {w : N}, Primitive w → ∃ d : ℕ, 0 < d ∧
    IntegralSupport Δ (starSubdivision Δ w) (fun x => (d : ℝ) * starHeight Δ w x)

def combine : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ Γ Λ : Set (Set (RealSpace N))},
    IsFan Δ → IsFan Γ → IsFan Λ → Subdivides Γ Δ → Subdivides Λ Γ →
    ∀ {f g}, IntegralSupport Δ Γ f → IntegralSupport Γ Λ g →
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n →
      IntegralSupport Δ Λ (fun x => (n : ℝ) * f x + g x)

def sequence : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ Γ : Set (Set (RealSpace N))},
    IsFan Δ → StarSequence Δ Γ → IsFan Γ ∧ Subdivides Γ Δ ∧
    ∃ f, IntegralSupport Δ Γ f
end GeoVolumeTwo.StarSupportSpec
