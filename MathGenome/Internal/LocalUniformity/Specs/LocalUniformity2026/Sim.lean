import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPetal
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Linearization
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RatN

namespace LocalUniformity.SimSpec

open InvSizeSpec InvRankDataSpec.Filtration InvPetalSpec
open scoped BigOperators

noncomputable section

universe u v

/-- Coordinates on the four copies of a coefficient space, in shift order. -/
def copyCoordinates {V : Type v} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (e : V ≃ₗ[ℝ] (Fin d → ℝ)) : (Fin 4 → V) ≃ₗ[ℝ] (Fin (4 * d) → ℝ) where
  toFun x j := e (x (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  invFun x c := e.symm (fun j => x (finProdFinEquiv (c, j)))
  left_inv x := by funext c; apply e.injective; ext j; simp
  right_inv x := by
    funext j
    change e (e.symm (fun k => x (finProdFinEquiv ((finProdFinEquiv.symm j).1, k))))
      (finProdFinEquiv.symm j).2 = x j
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg x (finProdFinEquiv.apply_symm_apply j)
  map_add' x y := by funext j; simp
  map_smul' a x := by funext j; simp

/-- The simultaneous restriction in Appendix R. The coefficient coordinates are
the fixed rational coordinates of the normalized common model. -/
def simultaneousRestrictionStatement : Prop :=
  ∀ (t Cin : ℕ), 0 < t → ∃ Cout : ℕ,
    ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A Cout N →
    ∀ (G : NilpotentLieGroup.{u,v}) (F : FilteredLieGroup G t) (l : ℕ),
      0 < l → RankAtMost F l →
      ∀ (d : Fin t → ℕ)
        (e : ∀ i : Fin t, CoefficientSpace F (i.val + 1) ≃ₗ[ℝ] (Fin (d i) → ℝ))
        (J : ∀ j, Submodule ℝ (Fin 4 → CoefficientSpace F j))
        (η : lastBracketSpace F l →ₗ[ℝ] ℝ),
        SignedNull F J η →
      ∀ (H : Finset ℕ) (B : Finset (Fin 4 → ℕ))
        (x : ∀ i : Fin t, ℕ → CoefficientSpace F (i.val + 1)),
        H ⊆ initialSegment N →
        (∀ i : Fin t, ControlledSubspace A Cin
          ((J (i.val + 1)).map (copyCoordinates (e i)).toLinearMap)) →
        (∀ i h, h ∈ H → ∀ j, |e i (x i h) j| ≤ Q A Cin) →
        (N : ℝ)^3 / Q A Cin ≤ (B.card : ℝ) →
        (∀ b ∈ B, (∀ c, b c ∈ H) ∧ b 0 + b 1 = b 2 + b 3 ∧
          ∀ i : Fin t, RjInQuotient A Cin N (i.val + 1)
            ((J (i.val + 1)).map (copyCoordinates (e i)).toLinearMap)
            (copyCoordinates (e i) (fun c => x i (b c))) ) →
        let W := fun i : Fin t => firstImage (J (i.val + 1))
        let P := fun i : Fin t => petalSpace (J (i.val + 1))
        let D := fun i : Fin t => doubleSpace (J (i.val + 1))
        ∃ (H' : Finset ℕ) (L U : ∀ i : Fin t, Submodule ℝ (CoefficientSpace F (i.val + 1)))
          (r : ∀ i : Fin t, Fin (d i) → ℚ) (m : ℕ) (β lo hi : Fin m → ℝ)
          (c : ∀ i : Fin t, CoefficientSpace F (i.val + 1))
          (a : ∀ i : Fin t, Fin m → CoefficientSpace F (i.val + 1))
          (err p : ∀ i : Fin t, ℕ → CoefficientSpace F (i.val + 1)),
          H' ⊆ H ∧ Dense A Cout H'.card N ∧ ControlledCount A Cout m ∧
          (∀ i, Disjoint (L i) (P i) ∧ L i ⊔ P i = D i ∧
            Disjoint (U i) (D i) ∧ U i ⊔ D i = W i ∧
            ControlledSubspace A Cout ((L i).map (e i).toLinearMap) ∧
            ControlledSubspace A Cout ((U i).map (e i).toLinearMap) ∧
            (∀ j, (rationalHeight (r i j) : ℝ) ≤ Q A Cout) ∧
            c i ∈ W i ∧ ∀ j, a i j ∈ L i) ∧
          (∀ j, 0 ≤ lo j ∧ lo j < hi j ∧ hi j ≤ 1 ∧ hi j - lo j ≤ 1 / 20) ∧
          (∀ h ∈ H',
            (∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Ico (lo j) (hi j)) ∧
            ∀ i, (∀ j, |e i (err i h) j| ≤ Q A Cout / (N : ℝ)^(i.val + 1)) ∧
              p i h ∈ P i ∧
              x i h = (e i).symm (fun j => (r i j : ℝ)) + err i h + c i +
                (∑ j, Int.fract (β j * (h : ℝ)) • a i j) + p i h) ∧
          (∀ b : Fin 4 → ℕ, (∀ c, b c ∈ H') → b 0 + b 1 = b 2 + b 3 →
            ∀ j, Int.fract (β j * (b 0 : ℝ)) + Int.fract (β j * (b 1 : ℝ)) =
              Int.fract (β j * (b 2 : ℝ)) + Int.fract (β j * (b 3 : ℝ)))

end

end LocalUniformity.SimSpec
