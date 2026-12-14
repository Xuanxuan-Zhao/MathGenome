import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize

open scoped BigOperators Matrix

namespace LocalUniformity.InvExtensionSpec

universe u v

noncomputable section

open InvSizeSpec

/-- Dimension and bracket heights in the specified adapted integral coordinates. -/
def ControlledModel {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) (A : ℝ) (c : ℕ) : Prop :=
  ControlledCount A c d ∧
    ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Q A c ∧ ChartSpec.RationalBasis B.basis M

/-- The map induced on right cosets by a lattice-preserving homomorphism. -/
def cosetMap {N P : NilpotentLieGroup.{u,v}} {k l : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (f : P.G →* N.G) (hf : Y.lattice ≤ X.lattice.comap f) :
    Y.Quotient → X.Quotient :=
  Quotient.map' f (fun a b h => by
    apply QuotientGroup.leftRel_apply.mpr
    simpa only [map_mul, map_inv] using (Subgroup.mem_comap.mp (hf (QuotientGroup.leftRel_apply.mp h))))

/-- The same lattice in source coordinates must be the entire pullback. -/
def embeddingComparison {N P : NilpotentLieGroup.{u,v}} {k l d e : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
    (f : P.G →* N.G) (hf : Y.lattice ≤ X.lattice.comap f) (K : ℝ) : Prop :=
  let ι := cosetMap f hf
  Function.Injective ι ∧
    ∀ x y, B.quotientDistance (ι x) (ι y) ≤ K * E.quotientDistance x y ∧
      E.quotientDistance x y ≤ K * B.quotientDistance (ι x) (ι y)

/-- A rational projection of a logarithm in the outer lattice grid stays in one
denominator grid. In particular a nonzero projection has a uniform gap. -/
def projectionGapStatement : Prop :=
  ∀ c : ℕ, ∃ C : ℕ, ∀ (A : ℝ) (d e M q : ℕ), 2 ≤ A →
    ControlledCount A c d → ControlledCount A c e →
    1 ≤ M → 0 < q → (M : ℝ) ≤ Q A c → (q : ℝ) ≤ Q A c →
    ∀ T : Matrix (Fin e) (Fin d) ℚ, RationalOpsSpec.MatrixBounded M T →
      ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Q A C ∧
        ∀ x ∈ GridsSpec.DenominatorGrid d q,
          let y := T.map ((↑) : ℚ → ℝ) *ᵥ x
          y ∈ GridsSpec.DenominatorGrid e D ∧
            (y ≠ 0 → 1 / (D : ℝ) ≤ ‖y‖)

/-- In a controlled model one denominator works for the projected logarithms
of all lattice points. The logarithms may have arbitrarily large numerators. -/
def latticeProjectionGapStatement : Prop :=
  ∀ s k c : ℕ, ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d e : ℕ)
      (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d),
      N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c → ControlledCount A c e →
      ∀ T : Matrix (Fin e) (Fin d) ℚ,
        (∀ i j, (InvSizeSpec.rationalHeight (T i j) : ℝ) ≤ Q A c) →
        ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Q A C ∧
          ∀ g ∈ X.lattice,
            let y := T.map ((↑) : ℚ → ℝ) *ᵥ ChartSpec.logCoords B.basis g
            y ∈ GridsSpec.DenominatorGrid e D ∧ (y ≠ 0 → 1 / (D : ℝ) ≤ ‖y‖)

/-- A rational Lie injection with controlled inverse on its image. In real
logarithmic coordinates the inverse is represented by a rational left inverse
extended to the ambient coordinates. -/
def injectionStatement : Prop :=
  ∀ s t k l c : ℕ, ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
    ∀ (N P : NilpotentLieGroup.{u,v}) (d e : ℕ)
      (X : FilteredNilmanifold N k) (Y : FilteredNilmanifold P l)
      (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e),
      N.lowerCentral (s + 1) = ⊥ → P.lowerCentral (t + 1) = ⊥ →
      ControlledModel B A c → ControlledModel E A c →
      ∀ (f : P.G →* N.G) (L : P.Algebra →ₗ⁅ℝ⁆ N.Algebra),
        Function.Injective f → (∀ z, f (P.exp z) = N.exp (L z)) →
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (E.basis i)) j) (Q A c)) →
        (∃ J : N.Algebra →ₗ[ℝ] P.Algebra, Function.LeftInverse J L ∧
          ∀ j i, RationalEntryHeightAtMost (E.basis.repr (J (B.basis j)) i) (Q A c)) →
        ∀ hf : Y.lattice = X.lattice.comap f,
          embeddingComparison B E f hf.le (Q A C)

/-- The intersection lattice on the connected subgroup of the specified
rational Lie subalgebra, in an intrinsic adapted integral basis. -/
def subgroupStatement : Prop :=
  ∀ s k c : ℕ, ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d e : ℕ)
      (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
      (S : LieSubalgebra ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ S),
      N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A c)) →
      ∃ (U : Subgroup N.G) (P : NilpotentLieGroup.{u,v})
        (Y : FilteredNilmanifold P k) (E : AdaptedIntegralBasis Y e)
        (f : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ S),
        (U : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
        IsRationalSubgroup X.lattice U ∧ Continuous f ∧ Continuous f.symm ∧
        (∀ z, (f (P.exp z) : N.G) = N.exp (L z : S)) ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (X.layer i).subgroupOf U) ∧
        ControlledModel E A C ∧
        let ι := U.subtype.comp f.toMonoidHom
        ∃ h : Y.lattice = X.lattice.comap ι,
          embeddingComparison B E ι h.le (Q A C)

/-- Extension on any subset of the ambient quotient, in particular the embedded
image. The factors of two account for combining the two real extensions. -/
def extensionStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ)
    (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
    (S : Set X.Quotient) (F : S → ℂ) (b L : ℝ),
    0 ≤ b → 0 ≤ L → (∀ x, ‖F x‖ ≤ b) →
    (∀ x y, dist (F x) (F y) ≤ L * B.quotientDistance x y) →
    ∃ G : X.Quotient → ℂ,
      (∀ x : S, G x = F x) ∧ (∀ x, ‖G x‖ ≤ 2 * b) ∧
      ∀ x y, dist (G x) (G y) ≤ (2 * L) * B.quotientDistance x y

/-- Product partitions with prescribed small support diameter in the maximum
metric, and uniform approximation by sampled values times pure tensors. -/
def productStatement : Prop :=
  ∀ n s k c p : ℕ, ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
    ∀ (N : Fin n → NilpotentLieGroup.{u,v}) (d : Fin n → ℕ)
      (X : ∀ i, FilteredNilmanifold (N i) k)
      (B : ∀ i, AdaptedIntegralBasis (X i) (d i)),
      (∀ i, (N i).lowerCentral (s + 1) = ⊥ ∧ ControlledModel (B i) A c) →
      let Z := ∀ i, (X i).Quotient
      let D := fun x y : Z => ‖fun i => (B i).quotientDistance (x i) (y i)‖
      ∃ (m : Fin n → ℕ) (center : ∀ i, Fin (m i) → (X i).Quotient)
        (w : ∀ i, Fin (m i) → (X i).Quotient → ℝ),
        (Fintype.card (∀ i, Fin (m i)) : ℝ) ≤ Q A C ∧
        (∀ i j x, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧
        (∀ i j x y, dist (w i j x) (w i j y) ≤ Q A C * (B i).quotientDistance x y) ∧
        (∀ i x, ∑ j, w i j x = 1) ∧
        (∀ x : Z, ∑ j : (∀ i, Fin (m i)), ∏ i, w i (j i) (x i) = 1) ∧
        (∀ j : (∀ i, Fin (m i)), ∀ x y : Z,
          (∏ i, w i (j i) (x i)) ≠ 0 → (∏ i, w i (j i) (y i)) ≠ 0 →
          D x y ≤ precision A p) ∧
        (∀ j : (∀ i, Fin (m i)), ∀ x y : Z,
          dist (∏ i, w i (j i) (x i)) (∏ i, w i (j i) (y i)) ≤ Q A C * D x y) ∧
        ∀ F : Z → ℂ, (∀ x, ‖F x‖ ≤ Q A c) →
          (∀ x y, dist (F x) (F y) ≤ Q A c * D x y) →
          ∀ x, dist (F x)
            (∑ j : (∀ i, Fin (m i)), F (fun i => center i (j i)) *
              ∏ i, (w i (j i) (x i) : ℂ)) ≤ precision A p

end

end LocalUniformity.InvExtensionSpec
