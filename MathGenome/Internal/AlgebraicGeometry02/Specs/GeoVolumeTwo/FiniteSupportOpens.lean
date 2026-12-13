import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.Data.Set.Card

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.FiniteSupportOpens

def finiteSubset : Prop :=
  ∀ {k : Type u} [Field k] (X : SchemeOverRing k),
    ClassicallyProjective X.hom → ∀ s : Set X.left, s.Finite →
      ∃ U : X.left.affineOpens, s ⊆ U.1

/-- A K-point lies in the scalar extension of U exactly when its
underlying morphism from Spec K has image in U. -/
def finiteList : Prop :=
  ∀ {k : Type u} [Field k] (X : SchemeOverRing k),
    ClassicallyProjective X.hom → ∀ d : ℕ, 0 < d →
    ∃ L : Finset X.left.affineOpens,
      ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
        (s : Set (FieldPoint X K)), s.Finite → s.ncard ≤ d →
        ∃ U ∈ L, ∀ p ∈ s, p.left ⁻¹ᵁ U.1 = ⊤

end Specs.GeoVolumeTwo.FiniteSupportOpens
