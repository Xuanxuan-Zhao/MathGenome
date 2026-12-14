import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPoly
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RatN
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Substitute

open scoped BigOperators

namespace LocalUniformity.InvOutsideSpec

open InvSizeSpec InvPolySpec

noncomputable section

universe u v

/-- A logarithmic coefficient in the inverse progression substitution.
The output coordinates are relative to the integer origin `origin`. -/
def reverseWeight {r : ℕ} (q : ℕ) (offset origin : Fin r → ℤ)
    (α β : Fin r → ℕ) : ℝ :=
  ∏ i, SubstituteSpec.binomialCoefficient (1 / (q : ℝ))
    (((origin i : ℝ) - (offset i : ℝ)) / (q : ℝ)) (α i) (β i)

def reverseCoefficient {r k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (q : ℕ) (offset origin : Fin r → ℤ) (X : MultiIndex r k → E)
    (β : MultiIndex r k) : E :=
  ∑ α, reverseWeight q offset origin α.val β.val • X α

def reversePoint {r : ℕ} (q : ℕ) (offset origin : Fin r → ℤ)
    (x : Fin r → ℝ) : Fin r → ℝ :=
  fun i => (x i + (origin i : ℝ) - (offset i : ℝ)) / (q : ℝ)

/-- At index zero the middle filtration has the same layer as at index one. -/
def middleLayer {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (W : ℕ → Submodule ℝ (HorizontalSpace N))
    (i : ℕ) : Set N.Algebra :=
  {X | X ∈ M.lieLayer (max 1 i) ∧ horizontalProjection N X ∈ W (max 1 i)}

/-- The middle polynomial has its coefficients in the indicated Lie filtration. -/
def SplitConclusion {N : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A : ℝ) (D n : ℕ) (W : ℕ → Submodule ℝ (HorizontalSpace N))
    (g : AdaptedPolynomial M.toFilteredLieGroup r) : Prop :=
  ∃ (ε p γ : AdaptedPolynomial M.toFilteredLieGroup r)
    (L : ℕ → LieSubalgebra ℝ N.Algebra) (H : Subgroup N.G),
    (∀ i, (L i : Set N.Algebra) = middleLayer M W i) ∧
    L 0 = L 1 ∧ Antitone L ∧ (∀ i, k < i → L i = ⊥) ∧
    (∀ i j (X Y : N.Algebra), X ∈ L i → Y ∈ L j → ⁅X, Y⁆ ∈ L (i + j)) ∧
    (H : Set N.G) = N.exp '' (L 1 : Set N.Algebra) ∧
    B.subgroupHeightAtMost H (Q A D) ∧
    SmoothAtScale B A D n ε ∧ RationalPolynomial B A D γ ∧
    (∀ x, g.eval x = ε.eval x * p.eval x * γ.eval x) ∧
    (∀ β, p.coefficient β ∈ L (totalDegree β.val)) ∧
    (∀ x, p.eval x ∈ H) ∧ ε.eval 0 = 1 ∧ p.eval 0 = 1 ∧ γ.eval 0 = 1

def splitStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d m n : ℕ)
      (B : AdaptedIntegralBasis M d) (A : ℝ)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
      (W : ℕ → Submodule ℝ (HorizontalSpace N))
      (g : AdaptedPolynomial M.toFilteredLieGroup r),
      2 ≤ A → 0 < n →
      B.structureConstantsHeightAtMost (Q A C) →
      ControlledHorizontalCoordinates B A C c →
      Antitone W →
      (∀ i, 0 < i → i ≤ max 1 k → ControlledSubspace A C ((W i).map c.toLinearMap)) →
      g.eval 0 = 1 →
      (∀ β : MultiIndex r k, 0 < totalDegree β.val →
        RjInQuotient A C n (totalDegree β.val) ((W (totalDegree β.val)).map c.toLinearMap)
          (c (horizontalProjection N (g.coefficient β)))) →
      SplitConclusion B A D n W g

/-- In particular, one may use the same controlled horizontal subspace at every order. -/
def splitConstantStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d m n : ℕ)
      (B : AdaptedIntegralBasis M d) (A : ℝ)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)) (W : Submodule ℝ (HorizontalSpace N))
      (g : AdaptedPolynomial M.toFilteredLieGroup r),
      2 ≤ A → 0 < n →
      B.structureConstantsHeightAtMost (Q A C) →
      ControlledHorizontalCoordinates B A C c →
      ControlledSubspace A C (W.map c.toLinearMap) →
      g.eval 0 = 1 →
      (∀ β : MultiIndex r k, 0 < totalDegree β.val →
        RjInQuotient A C n (totalDegree β.val) (W.map c.toLinearMap)
          (c (horizontalProjection N (g.coefficient β)))) →
      SplitConclusion B A D n (fun _ => W) g

def productsStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d n : ℕ)
      (B : AdaptedIntegralBasis M d) (A : ℝ)
      (g h : AdaptedPolynomial M.toFilteredLieGroup r),
      2 ≤ A → ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      (SmoothAtScale B A C n g → SmoothAtScale B A C n h →
        ∃ p : AdaptedPolynomial M.toFilteredLieGroup r,
          (∀ x, p.eval x = g.eval x * h.eval x) ∧ SmoothAtScale B A D n p) ∧
      (RationalPolynomial B A C g → RationalPolynomial B A C h →
        ∃ p : AdaptedPolynomial M.toFilteredLieGroup r,
          (∀ x, p.eval x = g.eval x * h.eval x) ∧ RationalPolynomial B A D p)

def reverseAdaptedStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k r : ℕ) (F : FilteredLieGroup N k)
    (p : AdaptedPolynomial F r) (q : ℕ) (offset origin : Fin r → ℤ), 0 < q →
    ∃ p' : AdaptedPolynomial F r,
      (∀ β, p'.coefficient β = reverseCoefficient q offset origin p.coefficient β) ∧
      ∀ x, p'.eval x = p.eval (reversePoint q offset origin x)

def smoothReverseStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d n m : ℕ)
      (B : AdaptedIntegralBasis M d) (A : ℝ)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (q : ℕ) (offset origin : Fin r → ℤ),
      2 ≤ A → 0 < n → 0 < q → (q : ℝ) ≤ Q A C →
      (n : ℝ) / Q A C ≤ (m : ℝ) →
      (∀ i, |(origin i : ℝ) - (offset i : ℝ)| ≤ Q A C * n) →
      SmoothAtScale B A C m p →
      ∃ p' : AdaptedPolynomial M.toFilteredLieGroup r,
        (∀ x, p'.eval x = p.eval (reversePoint q offset origin x)) ∧
        SmoothAtScale B A D n p'

/-- The reversibility bound keeps the exact denominator loss `q ^ k`. -/
def rationalReverseStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k r : ℕ) (M : FilteredNilmanifold N k)
    (d : ℕ) (B : AdaptedIntegralBasis M d) (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (q D : ℕ) (offset origin : Fin r → ℤ),
    0 < q → 0 < D →
    (∀ β j, ∃ z : ℤ, (D : ℝ) * B.basis.repr (p.coefficient β) j = (z : ℝ)) →
    ∃ p' : AdaptedPolynomial M.toFilteredLieGroup r,
      (∀ x, p'.eval x = p.eval (reversePoint q offset origin x)) ∧
      ∀ β j, ∃ z : ℤ, ((D * q ^ k : ℕ) : ℝ) * B.basis.repr (p'.coefficient β) j = (z : ℝ)

/-- A controlled progression step preserves the size convention for the rational factor. -/
def rationalReverseControlledStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d : ℕ)
      (B : AdaptedIntegralBasis M d) (A : ℝ)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (q : ℕ) (offset origin : Fin r → ℤ),
      2 ≤ A → 0 < q → (q : ℝ) ≤ Q A C →
      RationalPolynomial B A C p →
      ∃ p' : AdaptedPolynomial M.toFilteredLieGroup r,
        (∀ x, p'.eval x = p.eval (reversePoint q offset origin x)) ∧
        RationalPolynomial B A D p'

/-- Transfer modulo rationals at the order of each output coefficient.
The subspaces may vary with order and are given in one controlled coordinate system. -/
def errorReverseStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (A : ℝ) (n m d q : ℕ) (offset origin : Fin r → ℤ)
      (W : ℕ → Submodule ℝ (Fin d → ℝ)) (X : MultiIndex r k → (Fin d → ℝ)),
      2 ≤ A → 0 < n → 0 < m → 0 < q → (q : ℝ) ≤ Q A C →
      (n : ℝ) / Q A C ≤ (m : ℝ) →
      (∀ i, |(origin i : ℝ) - (offset i : ℝ)| ≤ Q A C * n) →
      Antitone W → (∀ i, 0 < i → i ≤ k → ControlledSubspace A C (W i)) →
      (∀ α, 0 < totalDegree α.val →
        RjInQuotient A C m (totalDegree α.val) (W (totalDegree α.val)) (X α)) →
      ∀ β, 0 < totalDegree β.val →
        RjInQuotient A D n (totalDegree β.val) (W (totalDegree β.val))
          (reverseCoefficient q offset origin X β)

end

end LocalUniformity.InvOutsideSpec
