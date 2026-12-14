import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RatN
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bracket

namespace LocalUniformity.InvMinimalPairCoordinatesSpec

open InvSizeSpec InvPairSpec InvPolySpec RatNSpec
open scoped Matrix

universe u v

/-- The fixed paired model and the smaller-class horizontal data at the original scale. -/
structure PairedHorizontalData {N : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (A : ℝ) (C n s : ℕ) (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) where
  S : LieSubalgebra ℝ (N.Algebra × N.Algebra)
  P : NilpotentLieGroup.{u,v}
  R : NilpotentLieGroup.{u,v}
  X : FilteredNilmanifold P k
  Y : FilteredNilmanifold R k
  e : ℕ
  t : ℕ
  BX : AdaptedIntegralBasis X e
  BY : AdaptedIntegralBasis Y t
  l : P.Algebra ≃ₗ⁅ℝ⁆ S
  L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra
  H : Finset (Point r)
  pair_space : (S : Set (N.Algebra × N.Algebra)) = pairLayer M 0
  dim_pair : ControlledCount A C e
  dim_quotient : ControlledCount A C t
  bracket_pair : BX.structureConstantsHeightAtMost (Q A C)
  bracket_quotient : BY.structureConstantsHeightAtMost (Q A C)
  height_pair : ∀ i j,
    RationalEntryHeightAtMost (B.basis.repr (l (BX.basis i)).val.1 j) (Q A C) ∧
    RationalEntryHeightAtMost (B.basis.repr (l (BX.basis i)).val.2 j) (Q A C)
  height_quotient : ∀ i j,
    RationalEntryHeightAtMost (BY.basis.repr (L (BX.basis j)) i) (Q A C)
  quotient_surjective : Function.Surjective L
  quotient_kernel : ∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η
  class_upper : R.lowerCentral s = ⊥
  class_lower : R.lowerCentral (s - 1) ≠ ⊥
  bounded_shifts : H ⊆ shifts r n
  dense_shifts : (n : ℝ) ^ r / Q A C ≤ (H.card : ℝ)
  a : H → N.G
  γ : H → N.G
  g : H → AdaptedPolynomial X.toFilteredLieGroup r
  p' : H → AdaptedPolynomial Y.toFilteredLieGroup r
  ζ : H → (R.lowerCentral (s - 1)).toSubmodule →ₗ[ℝ] ℝ
  factorization : ∀ h : H, p.eval (realPoint h.val) = a h * γ h
  fractional : ∀ (h : H) j (hj : j ≤ d),
    M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra) →
    ∀ i, firstLayerCoords B hj (N.log (a h)) i =
      Int.fract (firstLayerCoords B hj (linearPartAt p h.val) i)
  trajectory : ∀ (h : H) x, let uv := pairTrajectory p h.val (a h) (γ h) x
    (l ((g h).logPolynomial x)).val = (N.log uv.1, N.log uv.2) ∧
    L ((g h).logPolynomial x) = (p' h).logPolynomial x
  horizontal : ∀ h, HorizontalConclusion BY A C n (s - 1) (p' h) (ζ h)
  frequency : ∀ (h : H) (z : P.Algebra) (Z₁ Z₂ : (N.lowerCentral s).toSubmodule)
    (hz : L z ∈ R.lowerCentral (s - 1)),
    (l z).val = (Z₁.val, Z₂.val) → ζ h ⟨L z, hz⟩ = η (Z₁ - Z₂)

/-- The derived subspace of the relative square is precisely the kernel of the
map to the second entry modulo the derived ideal and the difference modulo
the brackets with the second layer. -/
def relativeSquareAbelianizationStatement : Prop :=
  ∀ {E : Type u} [LieRing E] [LieAlgebra ℝ E]
    (J : LieIdeal ℝ E) (S : LieSubalgebra ℝ (E × E)),
    (∀ z : E × E, z ∈ S ↔ z.1 - z.2 ∈ J) →
    ∀ z : S, z ∈ LieModule.lowerCentralSeries ℝ S S 1 ↔
      z.val.2 ∈ LieModule.lowerCentralSeries ℝ E E 1 ∧
        z.val.1 - z.val.2 ∈ ⁅(⊤ : LieIdeal ℝ E), J⁆

/-- Common equations on the actual relative square and controlled coordinates for
their projection to the original abelianization. The off-diagonal rows are
represented on the ambient algebra, and restrict to rows on J/[g,J]. -/
structure Coordinates {N : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d}
    {p : AdaptedPolynomial M.toFilteredLieGroup r} {A : ℝ} {C n s : ℕ}
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (data : PairedHorizontalData B p A C n s η) (D : ℕ) where
  J : LieIdeal ℝ N.Algebra
  layer_eq : (J : Set N.Algebra) = M.lieLayer 2
  derived_le : N.lowerCentral 2 ≤ J
  j : ℕ
  hj : j ≤ d
  tail_eq : M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra)
  firstLift : (Fin j → ℝ) →ₗ[ℝ] N.Algebra
  lift_split : ∀ x, x - firstLift (firstLayerCoords B hj x) ∈ J
  lift_right : ∀ x, firstLayerCoords B hj (firstLift x) = x
  m : ℕ
  l : ℕ
  c : HorizontalSpace N ≃ₗ[ℝ] (Fin l → ℝ)
  horizontal_height : ControlledHorizontalCoordinates B A D c
  dim_first : ControlledCount A D j
  dim_rows : ControlledCount A D m
  firstMatrix : Matrix (Fin j) (Fin l) ℚ
  first_height : ∀ i t, (rationalHeight (firstMatrix i t) : ℝ) ≤ Q A D
  first_eq : ∀ x, realMap firstMatrix (c (horizontalProjection N x)) = firstLayerCoords B hj x
  T : Matrix (Fin m) (Fin data.e) ℚ
  aMatrix : Matrix (Fin m) (Fin l) ℚ
  bMatrix : Matrix (Fin m) (Fin d) ℚ
  T_height : ∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A D
  a_height : ∀ i t, (rationalHeight (aMatrix i t) : ℝ) ≤ Q A D
  b_height : ∀ i t, (rationalHeight (bMatrix i t) : ℝ) ≤ Q A D
  b_kills : (⁅(⊤ : LieIdeal ℝ N.Algebra), J⁆).toSubmodule ≤
    ((realMap bMatrix).comp B.basis.equivFun.toLinearMap).ker
  row_split : ∀ x : data.P.Algebra,
    realMap T (data.BX.basis.equivFun x) =
      realMap aMatrix (c (horizontalProjection N (data.l x).val.2)) +
        realMap bMatrix (B.basis.equivFun ((data.l x).val.1 - (data.l x).val.2))
  bracket_height : ∀ i j₁ j₂,
    RationalEntryHeightAtMost
      (realMap bMatrix (B.basis.equivFun
        ⁅firstLift (Pi.single j₁ 1), firstLift (Pi.single j₂ 1)⁆) i) (Q A D)
  H' : Finset (Point r)
  representative : data.H
  subset : H' ⊆ data.H
  representative_mem : representative.val ∈ H'
  dense : (n : ℝ) ^ r / Q A D ≤ (H'.card : ℝ)
  residual : ∀ (h : data.H), h.val ∈ H' → ∀ β : MultiIndex r k, 0 < totalDegree β.val →
    Rj A D n (totalDegree β.val) (realMap T (data.BX.basis.equivFun ((data.g h).coefficient β)))
  kills_shorter : ∀ X : Fin (s - 1) → data.P.Algebra,
    (∀ i, realMap T (data.BX.basis.equivFun (X i)) = 0) →
    data.ζ representative (leftNestedBracket data.R (s - 1) (data.L ∘ X)) = 0
  W₀ : Submodule ℝ (Fin l → ℝ)
  W₀_controlled : ControlledSubspace A D W₀
  W₀_eq : W₀ =
    (LinearMap.ker ((realMap T).comp data.BX.basis.equivFun.toLinearMap)).map
      (c.toLinearMap.comp ((horizontalProjection N).comp
        (((LieHom.snd ℝ N.Algebra N.Algebra).comp (data.S.incl.comp data.l.toLieHom)).toLinearMap)))
  liftMatrix : Matrix (Fin data.e) (Fin l) ℚ
  lift_height : ∀ i t, (rationalHeight (liftMatrix i t) : ℝ) ≤ Q A D
  lift_mem : ∀ w ∈ W₀, realMap T (realMap liftMatrix w) = 0
  lift_proj : ∀ w ∈ W₀, let z := data.BX.basis.equivFun.symm (realMap liftMatrix w)
    c (horizontalProjection N (data.l z).val.2) = w
  coefficient_near : ∀ β : MultiIndex r k, 0 < totalDegree β.val →
    ∃ w ∈ W₀, Rj A D n (totalDegree β.val) (c (horizontalProjection N (p.coefficient β)) - w)
  lift_exact : ∀ x, c (horizontalProjection N x) ∈ W₀ →
    ∃ z : data.P.Algebra, realMap T (data.BX.basis.equivFun z) = 0 ∧
      (data.l z).val.2 = x ∧ (data.l z).val.1 - x ∈ J
  off_bracket : ∀ x y : N.Algebra, realMap bMatrix (B.basis.equivFun ⁅x, y⁆) = 0 →
    ∃ z : data.P.Algebra, realMap T (data.BX.basis.equivFun z) = 0 ∧
      (data.l z).val = (⁅x, y⁆, 0)

/-- The size exponent is uniform over the models and shifts, at fixed degree,
number of variables, and input exponent. -/
def pairedCoordinatesStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (A : ℝ) (n s : ℕ) (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ),
      2 ≤ A → 0 < n → 2 ≤ s → ControlledCount A C d →
      B.structureConstantsHeightAtMost (Q A C) →
      ∀ data : PairedHorizontalData B p A C n s η, Nonempty (Coordinates data D)

end LocalUniformity.InvMinimalPairCoordinatesSpec
