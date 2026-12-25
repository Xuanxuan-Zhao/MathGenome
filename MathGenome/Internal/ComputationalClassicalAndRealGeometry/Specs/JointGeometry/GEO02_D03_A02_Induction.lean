import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Discard

open Specs.CommutativeAlgebraNotes.IdealTorsion (localCohomology)

namespace Specs.JointGeometry.Induction

open Residual Discard

universe u

/-- Cohomology of the regular cut in the support range of the next residual. -/
def cutCohomologyBoundType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G → ∀ (j : Fin G.length), j.val < n →
    ∀ c : ℕ, localCohomologyBound G j.val c →
    ∀ (L : Ideal (S K n)), I G (j.val + 1) ≤ L → t K n ∈ L.radical →
    ∀ q : ℕ, (q : ℕ∞) < (L.map (Ideal.Quotient.mk (I G (j.val + 1)))).height →
    ∀ x : (localCohomology L (q : ℤ)).obj (ModuleCat.of (S K n) (B G j)),
      t K n ^ (2 * c) • x = 0

/-- Annihilators of the old saturation quotient and of the new discarded ideal
combine to annihilate the new saturation quotient. -/
def saturationStepType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (G : List (S K n)) (j : Fin G.length)
    (s : Finset (Ideal (B G j))), IsDecomposition (cutIdeal G j) s →
    ∀ r c : ℕ,
    (∀ x ∈ I G j.val, t K n ^ r * x ∈ J G j.val) →
    (let τ := Ideal.Quotient.mk (cutIdeal G j) (t K n)
     ∀ x ∈ P τ s, τ ^ c * x = 0) →
    ∀ x ∈ I G (j.val + 1), t K n ^ (r + c) * x ∈ J G (j.val + 1)

/-- The elementwise ideal inclusion in the second conclusion expresses
annihilation of the subquotient `Iᵢ/Jᵢ`. The last residual may be zero. -/
def prefixAnnihilatorsType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G →
    ∀ (s : ∀ j : Fin G.length, Finset (Ideal (B G j))) (ks : ℕ → ℕ),
    (∀ j : Fin G.length, j.val < n → IsDecomposition (cutIdeal G j) (s j)) →
    (∀ j : Fin G.length, j.val < n → ks (j.val + 1) = k (cutIdeal G j) (s j)) →
    ∀ i : ℕ, i ≤ G.length → i ≤ n →
      localCohomologyBound G i (b ks i) ∧
      ∀ x ∈ I G i, t K n ^ a ks i * x ∈ J G i

/-- At a zero residual the same exponent gives a power in the prefix ideal. -/
def zeroResidualPowerType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G →
    ∀ (s : ∀ j : Fin G.length, Finset (Ideal (B G j))) (ks : ℕ → ℕ),
    (∀ j : Fin G.length, j.val < n → IsDecomposition (cutIdeal G j) (s j)) →
    (∀ j : Fin G.length, j.val < n → ks (j.val + 1) = k (cutIdeal G j) (s j)) →
    ∀ i : ℕ, i ≤ G.length → i ≤ n → I G i = ⊤ →
      t K n ^ a ks i ∈ J G i

end Specs.JointGeometry.Induction
