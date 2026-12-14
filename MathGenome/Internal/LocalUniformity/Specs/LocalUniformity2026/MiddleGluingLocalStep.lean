import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluingCoordinates
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluingScalar

namespace LocalUniformity.MiddleGluingLocalStepSpec

open MiddleGluingSpec MiddleGluingCoordinatesSpec BchSpec

universe u v

/-- Pointwise products in logarithmic coordinates, with a common denominator
and no size restriction on rational numerators. -/
def logProductBoundsStatement : Prop :=
  ∀ k s : ℕ,
    ∃ (K C : ℝ) (D J : ℕ), 0 < K ∧ 0 < C ∧
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d Q : ℕ)
      (Y : AdaptedIntegralBasis M d), N.lowerCentral (s + 1) = ⊥ →
      1 ≤ Q → Y.structureConstantsHeightAtMost Q →
      let R := RationalOpsSpec.iteratedBudget d Q J
      ∀ (g h : ℝ → N.G),
        (∀ H A : ℝ, 0 < H → 0 ≤ A → K * A ≤ Q →
          Y.smoothOn g (gridInterval H) A → Y.smoothOn h (gridInterval H) A →
          Y.smoothOn (g * h) (gridInterval H) (C * R)) ∧
        (∀ A B : ℝ, Y.denominatorAtMost g A → Y.denominatorAtMost h B →
          Y.denominatorAtMost (g * h) ((R : ℝ) * (A * B) ^ D * k.factorial))

/-- Substitution of the original residue and grid modulus in the smooth factor. -/
def smoothRestrictStatement : Prop :=
  ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d : ℕ)
      (Y : AdaptedIntegralBasis M d) (g : ℝ → N.G)
      {P V A : ℝ} (_hP : 0 < P) (_hPV : P ≤ V) (_hA : 0 ≤ A)
      {p r : ℕ} (_hp : (p : ℝ) ≤ 2 * P) (_hr : r ≤ p),
      Y.smoothOn g (gridInterval V) A →
      Y.smoothOn (restrictGrid p r g) (gridInterval (V / P)) (C * A)

/-- Affine substitution by integral coefficients preserves bounded denominators. -/
def denominatorRestrictStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (Y : AdaptedIntegralBasis M d) {g : ℝ → N.G} {A : ℝ}
    (p r : ℕ), Y.denominatorAtMost g A →
      Y.denominatorAtMost (restrictGrid p r g) (A * k.factorial)

/-- Inversion preserves both bounds. -/
def inverseBoundsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (Y : AdaptedIntegralBasis M d) (s : ℕ), N.lowerCentral (s + 1) = ⊥ →
    ∀ g : ℝ → N.G,
      (∀ H A, Y.smoothOn g (gridInterval H) A → Y.smoothOn g⁻¹ (gridInterval H) A) ∧
      (∀ A, Y.denominatorAtMost g A → Y.denominatorAtMost g⁻¹ A)

/-- Intrinsic membership in a stage, using the shared coefficient spaces. -/
def InStage {N : NilpotentLieGroup.{u,v}} {k : ℕ} {F : FilteredLieGroup N k}
    (B : GradedSubgroup F) (L : LieFiltration N k) (j : ℕ) (g : ℝ → N.G) : Prop :=
  ∃ X : Fin (k + 1) → N.Algebra,
    (∀ i : Fin (k + 1), X i ∈ stageSpace B L j i) ∧ g = polynomialMap N X

/-- One descent after rational recovery. The four bound implications encode
the two corrections, on the same grid labels and with the original residues. -/
def descendOneStageStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d Q : ℕ}
    {M : FilteredNilmanifold N k} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k),
    (∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i) →
    ∀ (j : ℕ) (T : StageMatrices Y.basis B L j Q), 1 ≤ Q →
    ∀ (X : Fin (k + 1) → N.Algebra),
    (∀ i : Fin (k + 1), X i ∈ stageSpace B L j i) →
    ∀ (S : Finset ℕ) (r : ℕ → ℕ) (e ρ b : ℕ → ℝ → N.G)
    {V H A B₀ A₁ A₂ W : ℝ},
    0 < V → 1 ≤ B₀ → 0 < W → 1 ≤ H → W * W < H →
    (d : ℝ) * Q * A₁ ≤ W → (Q : ℝ) ^ ((k + 1) * (d * d)) * A₁ ≤ W →
    ∀ (J : ℕ), 1 ≤ J → W ≤ J →
    2 * (((2 * J ^ 2 + 1) * J ^ 2) ^ d) ≤ S.card →
    (∀ (i : Fin (k + 1)) (a : Fin d), MiddleGluingScalarSpec.Approximable i.val B₀ V
      (realMatrix (T.project i) (Y.basis.equivFun (X i)) a)) →
    (∀ p ∈ S, InStage B L j (e p) ∧ InStage B L j (ρ p) ∧ B.Contains (b p) ∧
      Y.smoothOn (e p) (gridInterval H) A ∧ Y.denominatorAtMost (ρ p) A ∧
      restrictGrid p (r p) (polynomialMap N X) = e p * b p * ρ p) →
    (∀ p ∈ S, ∀ f g : ℝ → N.G,
      Y.smoothOn f (gridInterval V) ((d : ℝ) * Q * B₀) →
      Y.smoothOn g (gridInterval H) A →
      Y.smoothOn ((restrictGrid p (r p) f)⁻¹ * g) (gridInterval H) A₁) →
    (∀ p ∈ S, ∀ f g : ℝ → N.G,
      Y.denominatorAtMost f ((Q : ℝ) ^ ((k + 1) * (d * d)) * B₀ ^ ((k + 1) * d)) →
      Y.denominatorAtMost g A → Y.denominatorAtMost (g * (restrictGrid p (r p) f)⁻¹) A₁) →
    (∀ f g : ℝ → N.G, Y.smoothOn f (gridInterval H) W →
      Y.smoothOn g (gridInterval H) A₁ → Y.smoothOn (f⁻¹ * g) (gridInterval H) A₂) →
    (∀ f g : ℝ → N.G, Y.denominatorAtMost f W →
      Y.denominatorAtMost g A₁ → Y.denominatorAtMost (g * f) A₂) →
    ∃ U : Finset ℕ, U ⊆ S ∧
      (S.card : ℝ) / (2 * (((2 * J ^ 2 + 1) * J ^ 2) ^ d : ℕ)) ≤ (U.card : ℝ) ∧
      ∃ g₂ : ℝ → N.G, InStage B L (j + 1) g₂ ∧
        ∀ p ∈ U, ∃ e₂ ρ₂ : ℝ → N.G,
          InStage B L (j + 1) e₂ ∧ InStage B L (j + 1) ρ₂ ∧ B.Contains (b p) ∧
          Y.smoothOn e₂ (gridInterval H) A₂ ∧ Y.denominatorAtMost ρ₂ A₂ ∧
          restrictGrid p (r p) g₂ = e₂ * b p * ρ₂

end LocalUniformity.MiddleGluingLocalStepSpec
