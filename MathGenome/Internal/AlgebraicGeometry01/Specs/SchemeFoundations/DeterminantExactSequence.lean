import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open SchemeFoundations.LineBundleSpecs

universe u

namespace Specs.SchemeFoundations.DeterminantExactSequence

/-- The rank of the locally free quotient of a short exact sequence. -/
def QuotientRank : Prop :=
  ∀ {X : Scheme.{u}} (S : ShortComplex X.Modules) (_ : S.ShortExact) (c d : ℕ),
    IsLocallyFreeOfRank S.X₁ c → IsLocallyFreeOfRank S.X₂ (c + d) →
      IsFiniteLocallyFree S.X₃ → IsLocallyFreeOfRank S.X₃ d

/-- The determinant comparison and its action on conormal-first wedges. -/
structure Cancellation {X : Scheme.{u}} (S : ShortComplex X.Modules) (c d : ℕ) where
  iso : tensor (exteriorPower S.X₂ (c + d)) (exteriorPower (dual S.X₁) c) ≅
    exteriorPower S.X₃ d
  section_formula (U : X.Opens) (a : Fin c → Γ(S.X₁, U)) (b : Fin d → Γ(S.X₂, U))
      (ℓ : Fin c → HomOn S.X₁ (unit X) U) :
    iso.hom.app U
      (tensorSection _ _ U
        (exteriorProduct S.X₂ (c + d) U (Fin.append (fun j ↦ S.f.app U (a j)) b))
        (exteriorProduct (dual S.X₁) c U
          (fun j ↦ (homToSheaf S.X₁ (unit X)).app (op U) (ℓ j)))) =
      Matrix.det (show Matrix (Fin c) (Fin c) Γ(X, U) from
        fun r s ↦ AdditiveHomOn.apply (ℓ r).val (Over.mk (𝟙 U)) (a s)) •
        (show Γ(exteriorPower S.X₃ d, U) from
          exteriorProduct S.X₃ d U (fun j ↦ S.g.app U (b j)))

/-- Canonical cancellation for a short exact sequence of constant-rank bundles. -/
def DeterminantCancelShortExact : Prop :=
  ∀ {X : Scheme.{u}} (S : ShortComplex X.Modules) (_ : S.ShortExact) (c d : ℕ),
    IsLocallyFreeOfRank S.X₁ c → IsLocallyFreeOfRank S.X₂ (c + d) →
      IsLocallyFreeOfRank S.X₃ d → Nonempty (Cancellation S c d)

end Specs.SchemeFoundations.DeterminantExactSequence
