import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.IndexDrop
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR03

open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.TOR04Spec
open Toric
universe u

/-- Chronological list of primitive star centers. -/
inductive Steps {N : Type u} [AddCommGroup N] :
    Set (Set (RealSpace N)) → List N → Set (Set (RealSpace N)) → Prop
  | done (Δ) : Steps Δ [] Δ
  | step {Δ Γ τ w ws} (fan : IsFan Δ) (mem : τ ∈ Δ) (prim : Primitive w)
      (inside : toReal N w ∈ relint τ)
      (tail : Steps (starSubdivision Δ w) ws Γ) : Steps Δ (w :: ws) Γ

def resolution : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}, IsFan Δ →
  ∃ Γ ws, Steps Δ ws Γ ∧ IsFan Γ ∧ Subdivides Γ Δ ∧ support Γ = support Δ ∧
    (∀ σ ∈ Γ, Regular σ) ∧ (∀ σ ∈ Δ, Regular σ → σ ∈ Γ) ∧
    ((∀ σ ∈ Δ, Regular σ) → ws = [] ∧ Γ = Δ) ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k],
      Nonempty (Model k Γ) ∧ Nonempty (Model k Δ) ∧
      ∀ (A : Model k Γ) (B : Model k Δ), Smooth A.X.hom ∧
        ∃ p, Induced A B (RingHom.id k) LinearMap.id p ∧ IsProper p ∧
          A.embedding.left ≫ p = B.embedding.left ∧
          ∀ σ (h : σ ∈ Δ), Regular σ → ∃ s : σ ∈ Γ,
            IsPullback (A.j σ s) (𝟙 _) p (B.j σ h)

end GeoVolumeTwo.TOR04Spec
