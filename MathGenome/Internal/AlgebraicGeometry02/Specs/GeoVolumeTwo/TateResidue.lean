import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TateDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace GeoVolumeTwo.TateResidueTypes
open Gauss TateDivision
universe u v

/-- A quotient is presented by any surjective K-algebra homomorphism. -/
def finite : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (n : ℕ) (A : Type v) [CommRing A] [Algebra K A]
    (π : Tate K n →ₐ[K] A), Function.Surjective π →
    ∀ (m : Ideal A) [m.IsMaximal], Module.Finite K (A ⧸ m)

def coordinates : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] (n : ℕ) (A : Type v) [CommRing A] [Algebra K A]
    (π : Tate K n →ₐ[K] A), Function.Surjective π →
    ∀ (m : Ideal A) [m.IsMaximal], ∃ e : (A ⧸ m) ≃ₐ[K] K,
      ∀ i : Fin n, ‖e (Ideal.Quotient.mk m (π (X K i)))‖ ≤ 1

end GeoVolumeTwo.TateResidueTypes
