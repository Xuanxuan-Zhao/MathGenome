import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRectangle
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RatN

open scoped BigOperators

namespace LocalUniformity.QuadSpec

noncomputable section

universe u v

open InvSizeSpec InvRankDataSpec InvRectangleSpec

/-- The coordinates of an ordered additive quadruple, in the order of the signs
in the rectangle average. -/
def shift (q : ShiftQuadruple) : Fin 4 → ℤ := ![q.1, q.2.1, q.2.2.1, q.2.2.2]

/-- Coordinates on the fourth power of the coefficient quotient, obtained by
using the same quotient coordinates in all four slots. -/
def quadrupleCoordinates {V : Type u} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (c : V ≃ₗ[ℝ] (Fin m → ℝ)) : (Fin 4 → V) →ₗ[ℝ] (Fin (4 * m) → ℝ) where
  toFun z j := c (z (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  map_add' x y := by ext j; simp
  map_smul' a x := by ext j; simp

/-- The signed frequency on four copies of the last bracket space. -/
def signedFrequency {V : Type u} [AddCommGroup V] [Module ℝ V]
    (η : V →ₗ[ℝ] ℝ) (z : Fin 4 → V) : ℝ :=
  η (z 0) + η (z 1) - η (z 2) - η (z 3)

/-- Equations (i-J) and (i-null). The bracket is tested on layer lifts of
quotient vectors. At rank at most `l` its value is independent of the lifts. -/
def quadrupleStatement : Prop :=
  ∀ t l C : ℕ, ∃ D L : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A L N →
    0 < t → 0 < l →
    ∀ (G : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold G t)
      (d e : ℕ) (B : AdaptedIntegralBasis M d)
      (a : Module.Basis (Fin e) ℝ (lastBracketSpace M l))
      (η : lastBracketSpace M l →ₗ[ℝ] ℝ)
      (f : IntegerSequence) (H : Finset ℤ) (φ : ShiftTest.{u,v} t)
      (g : ℤ → M.AdaptedPolynomial) (F : ℤ → M.Quotient → ℂ),
      RankAtMost M l →
      InvVerticalSpec.CentralBasisBounds B a A C →
      InvVerticalSpec.FrequencyHeight a (Q A C) η → η ≠ 0 →
      OneBoundedOnIntegers f → (∀ n, n ∉ interval N → f n = 0) →
      H ⊆ interval N → Dense A C H.card N →
      φ.IsControlled A C →
      (∀ q ∈ additiveQuadruples H, ∀ x : ℤ,
        IsControlledNilsequence.{u,v} A C (t - 1) (fun n =>
          φ.eval (shift q 0) n * φ.eval (shift q 1) (n + x) *
            conjugate (φ.eval (shift q 2) n * φ.eval (shift q 3) (n + x)))) →
      (∀ h ∈ H, (g h).eval M 0 = 1 ∧
        (∀ i, ‖B.basis.equivFun ((g h).coefficient i)‖ ≤ Q A C) ∧
        InvPolySpec.HasVerticalFrequency M η (F h) ∧
        InvPairSpec.ControlledObservable B A C (F h)) →
      (∀ h ∈ H, LargeMean A C (correlation N f (fun k n =>
        φ.eval k n * F k (QuotientGroup.mk ((g k).eval M (n : ℝ)))) h)) →
      ∃ (m : Fin (t + 1) → ℕ)
        (c : ∀ i : Fin (t + 1), CoefficientSpace M i ≃ₗ[ℝ] (Fin (m i) → ℝ))
        (J : ∀ i : Fin (t + 1), Submodule ℝ (Fin 4 → CoefficientSpace M i))
        (S : Finset ShiftQuadruple),
        S ⊆ additiveQuadruples H ∧ (N : ℝ)^3 / Q A D ≤ (S.card : ℝ) ∧
        (∀ (i : Fin (t + 1)), 0 < i.val →
          ControlledCount A D (m i) ∧
          (∃ T : Matrix (Fin (m i)) (Fin d) ℚ,
            (∀ j k, (rationalHeight (T j k) : ℝ) ≤ Q A D) ∧
            ∀ X : lieLayerSpace M i,
              c i (coefficientProjection M i X) =
                RatNSpec.realMap T (B.basis.equivFun (X : G.Algebra))) ∧
          ControlledSubspace A D ((J i).map (quadrupleCoordinates (c i))) ∧
          ∀ q ∈ S, RjInQuotient A D N i
            ((J i).map (quadrupleCoordinates (c i)))
            (quadrupleCoordinates (c i) (fun j => projectedCoefficient (g (shift q j)) i))) ∧
        ∀ (w : Fin l → Fin (t + 1)), (∀ j, 0 < (w j).val) →
          (∑ j, (w j).val) = t →
          ∀ (X : ∀ j, Fin 4 → lieLayerSpace M (w j)) (Z : Fin 4 → lastBracketSpace M l),
            (∀ j, (fun b => coefficientProjection M (w j) (X j b)) ∈ J (w j)) →
            (∀ b, (Z b : G.Algebra) =
              (InvPolySpec.leftNestedBracket G l (fun j => (X j b : G.Algebra)) : G.Algebra)) →
            signedFrequency η Z = 0

end

end LocalUniformity.QuadSpec
