import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RationalOps

open scoped BigOperators

namespace LocalUniformity.MiddleGluingSpec

universe u v

/-- The degree subspaces of the logarithm of the middle subgroup.
The lowering condition is translation invariance in logarithmic coordinates. -/
structure GradedSubgroup {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (F : FilteredLieGroup N k) where
  space : ℕ → Submodule ℝ N.Algebra
  layer_le : ∀ i, (space i : Set N.Algebra) ⊆ F.lieLayer i
  decreasing : Antitone space
  bracket_mem : ∀ {i j X Y}, X ∈ space i → Y ∈ space j → ⁅X, Y⁆ ∈ space (i + j)

namespace GradedSubgroup

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {F : FilteredLieGroup N k} (B : GradedSubgroup F)

/-- Membership is in the polynomial subgroup, with the degree-dependent
subspace used also for filtered images. -/
def Contains (g : ℝ → N.G) : Prop :=
  ∃ X : Fin (k + 1) → N.Algebra,
    (∀ i : Fin (k + 1), X i ∈ B.space i) ∧
    ∀ s : ℝ, g s = N.exp (∑ i : Fin (k + 1), s ^ (i : ℕ) • X i)

/-- A spanning family in each degree, padded to the ambient dimension. -/
def HeightAtMost (Y : Module.Basis (Fin d) ℝ N.Algebra) (Q : ℝ) : Prop :=
  ∀ i : Fin (k + 1), ∃ W : Fin d → N.Algebra,
    Submodule.span ℝ (Set.range W) = B.space i ∧
    ∀ a b, RationalEntryHeightAtMost (Y.repr (W a) b) Q

end GradedSubgroup

/-- One controlled ambient model and its graded middle subgroup. -/
structure Model (k : ℕ) where
  group : NilpotentLieGroup.{u,v}
  manifold : FilteredNilmanifold group k
  dim : ℕ
  basis : AdaptedIntegralBasis manifold dim
  middle : GradedSubgroup manifold.toFilteredLieGroup

/-- Affine restriction to the translated grid with modulus `p`. -/
def restrictGrid {G : Type v} (p r : ℕ) (g : ℝ → G) : ℝ → G :=
  fun s => g ((r : ℝ) + (p : ℝ) * s)

def gridInterval (H : ℝ) : ShortInterval := ⟨0, H⟩

end LocalUniformity.MiddleGluingSpec

namespace LocalUniformity.MiddleGluingCoordinatesSpec
noncomputable section

open MiddleGluingSpec BchSpec
open scoped Matrix

universe u v

variable {N : NilpotentLieGroup.{u,v}} {k : ℕ} {F : FilteredLieGroup N k}

/-- Intersect the target filtration with each coefficient layer before
adding the corresponding middle subspace. -/
def stageSpace (B : GradedSubgroup F) (L : LieFiltration N k)
    (j i : ℕ) : Submodule ℝ N.Algebra :=
  B.space i ⊔ (L.layer (max i j)).toSubmodule

structure StageMatrices {d : ℕ} (Y : Module.Basis (Fin d) ℝ N.Algebra)
    (B : GradedSubgroup F) (L : LieFiltration N k) (j Q : ℕ) where
  project : Fin (k + 1) → Matrix (Fin d) (Fin d) ℚ
  lift : Fin (k + 1) → Matrix (Fin d) (Fin d) ℚ
  project_bound : ∀ i, RationalOpsSpec.MatrixBounded Q (project i)
  lift_bound : ∀ i, RationalOpsSpec.MatrixBounded Q (lift i)
  project_zero : ∀ i (X : N.Algebra),
    ((project i).map (Rat.castHom ℝ)).mulVecLin (Y.equivFun X) = 0 ↔
      X ∈ stageSpace B L (j + 1) i
  lift_mem : ∀ (i : Fin (k + 1)) (x : Fin d → ℝ),
    Y.equivFun.symm (((lift i).map (Rat.castHom ℝ)).mulVecLin x) ∈ stageSpace B L j i
  lift_fix : ∀ (i : Fin (k + 1)) (X : N.Algebra), X ∈ stageSpace B L j i →
    ((lift i).map (Rat.castHom ℝ)).mulVecLin (Y.equivFun X) = Y.equivFun X
  project_mem : ∀ (i : Fin (k + 1)) (X : N.Algebra), X ∈ stageSpace B L j i →
    Y.equivFun.symm (((project i).map (Rat.castHom ℝ)).mulVecLin (Y.equivFun X)) ∈
      stageSpace B L j i
  project_fix : ∀ i (x : Fin d → ℝ),
    ((project i).map (Rat.castHom ℝ)).mulVecLin
      (((project i).map (Rat.castHom ℝ)).mulVecLin x) =
        ((project i).map (Rat.castHom ℝ)).mulVecLin x
  project_compat : ∀ (i v : Fin (k + 1)), i ≤ v → ∀ x : Fin d → ℝ,
    ((project i).map (Rat.castHom ℝ)).mulVecLin
      (((project v).map (Rat.castHom ℝ)).mulVecLin x) =
        ((project i).map (Rat.castHom ℝ)).mulVecLin x


/-- Height bound for both matrices, obtained from at most twice the ambient
dimension many spanning columns. -/
def stageMatrixHeight (d Q : ℕ) : ℕ :=
  2 * RationalOpsSpec.sumBound (d + d) (Q * RationalOpsSpec.inverseBound (d + d) Q)

def stageMatricesExistStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}
    {d : ℕ} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k),
    (∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i) →
    ∀ Q : ℕ, 1 ≤ Q → B.HeightAtMost Y.basis Q → ∀ j : ℕ,
      Nonempty (StageMatrices Y.basis B L j (stageMatrixHeight d Q))

/-- The exact unscaled polynomial with a prescribed coefficient array. -/
def polynomialMap (N : NilpotentLieGroup.{u,v}) {k : ℕ}
    (X : Fin (k + 1) → N.Algebra) : ℝ → N.G :=
  fun t => N.exp (∑ i : Fin (k + 1), t ^ i.val • X i)

/-- The stages carry pointwise multiplication and affine restriction and
recover precisely the logarithmic coefficient arrays. -/
structure Stages (B : GradedSubgroup F) (L : LieFiltration N k) where
  group : ℕ → Subgroup (ℝ → N.G)
  mem_iff : ∀ j g, g ∈ group j ↔
    ∃ X : Fin (k + 1) → N.Algebra, (∀ i : Fin (k + 1), X i ∈ stageSpace B L j i) ∧ g = polynomialMap N X
  first : ∀ g, g ∈ group 1 ↔ F.IsAdapted g
  last : ∀ g, g ∈ group (k + 1) ↔ B.Contains g
  middle : ∀ j g, B.Contains g → g ∈ group j
  restrict : ∀ j : ℕ, ℕ → ℕ → group j →* group j
  restrict_value : ∀ j p r g, (restrict j p r g).val = restrictGrid p r g.val
  coefficients : ∀ j, group j → Fin (k + 1) → N.Algebra
  coefficients_value : ∀ j g, g.val = polynomialMap N (coefficients j g)
  coefficients_mem : ∀ j g (i : Fin (k + 1)), coefficients j g i ∈ stageSpace B L j i
  ofArray : ∀ j (X : Fin (k + 1) → N.Algebra), (∀ i : Fin (k + 1), X i ∈ stageSpace B L j i) → group j
  ofArray_value : ∀ j X hX, (ofArray j X hX).val = polynomialMap N X
  ofArray_coefficients : ∀ j X hX, coefficients j (ofArray j X hX) = X

/-- The real action of the rational matrix on ambient basis coordinates. -/
noncomputable def realMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  (A.map (Rat.castHom ℝ)).mulVecLin

noncomputable def projectedCoordinates {d : ℕ} {B : GradedSubgroup F} {L : LieFiltration N k}
    (S : Stages B L) (Y : Module.Basis (Fin d) ℝ N.Algebra) {j Q : ℕ}
    (T : StageMatrices Y B L j Q) (g : S.group j) : Fin (k + 1) → Fin d → ℝ :=
  fun i => realMatrix (T.project i) (Y.equivFun (S.coefficients j g i))

/-- A family of bounded rational matrices preserves smooth coefficient
bounds up to its operator norm and clears denominators simultaneously. -/
def matrixFamilyBoundsStatement : Prop :=
  ∀ {k d Q : ℕ} (A : Fin (k + 1) → Matrix (Fin d) (Fin d) ℚ),
    1 ≤ Q → (∀ i, RationalOpsSpec.MatrixBounded Q (A i)) →
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ ((k + 1) * (d * d)) ∧
      ∀ x : Fin (k + 1) → Fin d → ℝ,
        (∀ i, ‖realMatrix (A i) (x i)‖ ≤ (d : ℝ) * Q * ‖x i‖) ∧
        ∀ r : ℕ, (∀ i a, ∃ z : ℤ, (r : ℝ) * x i a = (z : ℝ)) →
          ∀ i a, ∃ z : ℤ, ((q * r : ℕ) : ℝ) * realMatrix (A i) (x i) a = (z : ℝ)

/-- The subgroup, exact projected-coordinate homomorphism, grid identity,
and smooth and rational bounds, with the same ambient basis throughout. -/
def stageSystemStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}
    {d : ℕ} (Y : AdaptedIntegralBasis M d) (B : GradedSubgroup M.toFilteredLieGroup)
    (L : LieFiltration N k), (∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i) →
    ∃ S : Stages B L,
      (∀ j X hX (H A : ℝ), 0 < H →
        (∀ i, ‖Y.basis.equivFun (X i)‖ ≤ A / H ^ i.val) →
        Y.smoothOn (S.ofArray j X hX).val (gridInterval H) A) ∧
      (∀ j X hX (r : ℕ), 0 < r →
        (∀ i a, ∃ z : ℤ, (r : ℝ) * (Y.basis.equivFun (X i)) a = (z : ℝ)) →
        Y.denominatorAtMost (S.ofArray j X hX).val r) ∧
      ∀ (j Q : ℕ) (T : StageMatrices Y.basis B L j Q),
        let C := projectedCoordinates S Y.basis T
        ∃ π : S.group j →* Multiplicative (Fin (k + 1) → Fin d → ℝ),
          (∀ g, π g = Multiplicative.ofAdd (C g)) ∧
          (∀ g, π g = 1 ↔ g.val ∈ S.group (j + 1)) ∧
          (∀ g p r (i : Fin (k + 1)) a,
            let c (v : ℕ) : Fin d → ℝ := if hv : v < k + 1 then C g ⟨v, hv⟩ else 0
            C (S.restrict j p r g) i a =
              (p : ℝ) ^ i.val * c i.val a +
                ∑ v ∈ Finset.Ioc i.val k,
                  (v.choose i.val : ℝ) * (p : ℝ) ^ i.val * (r : ℝ) ^ (v - i.val) *
                    realMatrix (T.project i) (c v) a) ∧
          (∀ g H A, Y.smoothOn g.val (gridInterval H) A →
            ∀ i a, |C g i a| ≤ ((d : ℝ) * Q * A) / H ^ i.val) ∧
          (1 ≤ Q → ∀ g R, Y.denominatorAtMost g.val R →
            ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (Q : ℝ) ^ ((k + 1) * (d * d)) * R ∧
              ∀ i a, ∃ z : ℤ, (q : ℝ) * C g i a = (z : ℝ))

end

end LocalUniformity.MiddleGluingCoordinatesSpec
