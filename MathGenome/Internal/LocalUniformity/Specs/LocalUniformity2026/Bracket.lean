import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPoly

namespace LocalUniformity.BracketSpec

open InvPolySpec InvSizeSpec

universe u v

/-- Ordinary total-degree adapted polynomials are closed under pointwise product. -/
def productStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k r : ℕ} {F : FilteredLieGroup N k}
    {g h : (Fin r → ℝ) → N.G}, IsAdapted F g → IsAdapted F h →
      IsAdapted F (fun x => g x * h x)

/-- Ordinary total-degree adapted polynomials are closed under pointwise inverse. -/
def inverseStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k r : ℕ} {F : FilteredLieGroup N k}
    {g : (Fin r → ℝ) → N.G}, IsAdapted F g → IsAdapted F (fun x => (g x)⁻¹)

/-- Translation, including the translated constant coefficient, preserves adaptation. -/
def translationStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k r : ℕ} {F : FilteredLieGroup N k}
    {g : (Fin r → ℝ) → N.G}, IsAdapted F g → ∀ h : Fin r → ℤ,
      IsAdapted F (fun x => g (fun i => x i + (h i : ℝ)))

/-- The full family of ordered brackets spans the indicated lower-central term. -/
def spanStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (s : ℕ), 0 < s →
    Submodule.span ℝ (Set.range fun X : Fin s → N.Algebra =>
      (leftNestedBracket N s X : N.Algebra)) = (N.lowerCentral s).toSubmodule

/-- In the last lower-central term, the bracket factors through abelianization
in every argument. -/
def horizontalBracketStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (s : ℕ), 0 < s → N.lowerCentral (s + 1) = ⊥ →
    ∀ X Y : Fin s → N.Algebra,
      (∀ j, horizontalProjection N (X j) = horizontalProjection N (Y j)) →
      leftNestedBracket N s X = leftNestedBracket N s Y

def oneEntryStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (X : Fin 1 → N.Algebra),
    (leftNestedBracket N 1 X : N.Algebra) = X 0

/-- A nonzero functional detects a bracket, and the maximum detected sum
of positive filtration indices lies between the class and the degree bound. -/
def weightStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k s : ℕ} (M : FilteredNilmanifold N k),
    0 < s → N.lowerCentral (s + 1) = ⊥ →
    ∀ η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ, η ≠ 0 →
      s ≤ topCharacterWeight M s η ∧ topCharacterWeight M s η ≤ k

/-- Uniform height control for the filtration and lower-central layers and
for the induced filtration in one set of abelianization coordinates. -/
def layerBasesStatement : Prop :=
  ∀ k C : ℕ, ∃ D : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (A : ℝ),
    2 ≤ A → ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
    (∀ i, ∃ W : Submodule ℝ (Fin d → ℝ),
      (W : Set (Fin d → ℝ)) = B.basis.equivFun '' M.lieLayer i ∧
      ControlledSubspace A D W) ∧
    (∀ j, ControlledSubspace A D ((N.lowerCentral j).toSubmodule.map
      B.basis.equivFun.toLinearMap)) ∧
    ∃ (m : ℕ) (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)),
      ControlledHorizontalCoordinates B A D c ∧
      ∀ i, ∃ W : Submodule ℝ (Fin m → ℝ),
        (W : Set (Fin m → ℝ)) = c '' horizontalLayer M i ∧ ControlledSubspace A D W

end LocalUniformity.BracketSpec
