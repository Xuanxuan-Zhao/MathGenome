import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricProper
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricSmooth
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.TOR03Spec
open Toric
universe u

def criteria : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ),
    (Smooth A.X.hom ↔ ∀ σ ∈ Δ, Regular σ) ∧
    (IsProper A.X.hom ↔ support Δ = Set.univ)

/-- The common torus maps are dense open immersions by Model.openT and
Model.dense. Their equality after composition witnesses birationality. -/
def subdivision : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {N : Type u} [AddCommGroup N]
    {Δ Θ : Set (Set (RealSpace N))} (A : Model k Δ) (B : Model k Θ),
    Subdivides Δ Θ →
      (∃! p, Induced A B (RingHom.id k) LinearMap.id p) ∧
      ∀ p, Induced A B (RingHom.id k) LinearMap.id p →
        IsProper p ∧ A.embedding.left ≫ p = B.embedding.left

end GeoVolumeTwo.TOR03Spec
