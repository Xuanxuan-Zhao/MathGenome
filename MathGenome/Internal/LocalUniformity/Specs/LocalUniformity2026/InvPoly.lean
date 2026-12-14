import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize

open scoped BigOperators

namespace LocalUniformity.InvPolySpec

noncomputable section

universe u v

/-- Total degree of a multi-index in `r` variables. -/
def totalDegree {r : ℕ} (β : Fin r → ℕ) : ℕ :=
  ∑ i, β i

/-- The multi-indices of total degree at most `k`, including zero. -/
def MultiIndex (r k : ℕ) := {β : Fin r → ℕ // totalDegree β ≤ k}

instance (r k : ℕ) : Fintype (MultiIndex r k) :=
  Fintype.ofInjective
    (fun β i => (⟨β.val i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := β.val) (fun j _ => Nat.zero_le (β.val j))
        (Finset.mem_univ i)).trans β.property)⟩ : Fin (k + 1)))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

/-- The ordinary monomial with no factorial or binomial normalization. -/
def monomial {r : ℕ} (β : Fin r → ℕ) (x : Fin r → ℝ) : ℝ :=
  ∏ i, x i ^ β i

variable {N : NilpotentLieGroup.{u, v}} {k r d : ℕ} {M : FilteredNilmanifold N k}

/-- An adapted polynomial in ordinary total degree, in exponential coordinates. -/
structure AdaptedPolynomial (F : FilteredLieGroup N k) (r : ℕ) where
  coefficient : MultiIndex r k → N.Algebra
  mem_layer : ∀ β, coefficient β ∈ F.lieLayer (totalDegree β.val)

variable {F : FilteredLieGroup N k}

def AdaptedPolynomial.logPolynomial (p : AdaptedPolynomial F r) (x : Fin r → ℝ) :
    N.Algebra :=
  ∑ β : MultiIndex r k, monomial β.val x • p.coefficient β

def AdaptedPolynomial.eval (p : AdaptedPolynomial F r) (x : Fin r → ℝ) : N.G :=
  N.exp (p.logPolynomial x)

def IsAdapted (F : FilteredLieGroup N k) (g : (Fin r → ℝ) → N.G) : Prop :=
  ∃ p : AdaptedPolynomial F r, p.eval = g

/-- Coefficientwise smoothness at the origin, in the ambient basis. -/
def SmoothAtScale (B : AdaptedIntegralBasis M d) (A : ℝ) (C n : ℕ)
    (p : AdaptedPolynomial M.toFilteredLieGroup r) : Prop :=
  0 < n ∧ ∀ (β : MultiIndex r k) (j : Fin d),
    |B.basis.repr (p.coefficient β) j| ≤ InvSizeSpec.Q A C / (n : ℝ) ^ totalDegree β.val

/-- One denominator for all coefficients, with unrestricted integral numerators. -/
def RationalPolynomial (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ)
    (p : AdaptedPolynomial M.toFilteredLieGroup r) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ InvSizeSpec.Q A C ∧
    ∀ (β : MultiIndex r k) (j : Fin d), ∃ z : ℤ,
      (q : ℝ) * B.basis.repr (p.coefficient β) j = (z : ℝ)

/-- Integrality on the logarithmic lattice of the central space. -/
def IntegralFrequency (M : FilteredNilmanifold N k) {T : Submodule ℝ N.Algebra}
    (η : T →ₗ[ℝ] ℝ) : Prop :=
  ∀ Z : T, N.exp (Z : N.Algebra) ∈ M.lattice → ∃ m : ℤ, η Z = (m : ℝ)

/-- A central Lie subspace coming from a connected rational subgroup. -/
def IsRationalCentralSpace (M : FilteredNilmanifold N k) (T : Submodule ℝ N.Algebra) : Prop :=
  (∀ (Z : T) (X : N.Algebra), ⁅(Z : N.Algebra), X⁆ = 0) ∧
    ∃ H : Subgroup N.G, IsRationalSubgroup M.lattice H ∧
      (T : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G)

def HasVerticalFrequency (M : FilteredNilmanifold N k) {T : Submodule ℝ N.Algebra}
    (η : T →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ) : Prop :=
  (∀ (Z : T) (X : N.Algebra), ⁅(Z : N.Algebra), X⁆ = 0) ∧
    IntegralFrequency M η ∧
    ∀ (Z : T) (x : M.Quotient),
      F (N.exp (Z : N.Algebra) • x) = additivePhase (η Z) * F x

/-- The horizontal vector space is the abelianization, with its actual quotient map. -/
abbrev HorizontalSpace (N : NilpotentLieGroup.{u, v}) :=
  N.Algebra ⧸ (N.lowerCentral 2).toSubmodule

def horizontalProjection (N : NilpotentLieGroup.{u, v}) :
    N.Algebra →ₗ[ℝ] HorizontalSpace N :=
  (N.lowerCentral 2).toSubmodule.mkQ

def horizontalLayer (M : FilteredNilmanifold N k) (i : ℕ) : Set (HorizontalSpace N) :=
  horizontalProjection N '' M.lieLayer i

/-- An (s)-entry left-nested bracket in the (s)th lower-central term.
It is the input at arity one, with zero as the extension to arity zero. -/
def leftNestedBracket (N : NilpotentLieGroup.{u, v}) :
    (s : ℕ) → (Fin s → N.Algebra) → (N.lowerCentral s).toSubmodule
  | 0, _ => 0
  | 1, X => ⟨X 0, by
      change X 0 ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 0
      simp⟩
  | s + 2, X =>
    let Z := leftNestedBracket N (s + 1) (fun i => X i.castSucc)
    ⟨⁅(Z : N.Algebra), X (Fin.last (s + 1))⁆, by
      change ⁅(Z : N.Algebra), X (Fin.last (s + 1))⁆ ∈
        LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra (s + 1)
      rw [LieModule.lowerCentralSeries_succ, ← lie_skew (Z : N.Algebra) (X (Fin.last (s + 1)))]
      exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) Z.property)⟩

/-- In class (s), the weight of a nonzero frequency on the last lower-central
term is the greatest sum of positive filtration indices of a bracket it detects.
The zero frequency gives the empty set of weights and hence weight zero. -/
def topCharacterWeight (M : FilteredNilmanifold N k) (s : ℕ)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) : ℕ :=
  sSup {w : ℕ | ∃ (i : Fin s → ℕ) (X : Fin s → N.Algebra),
    (∀ j, 0 < i j ∧ X j ∈ M.lieLayer (i j)) ∧
      w = ∑ j, i j ∧ η (leftNestedBracket N s X) ≠ 0}

/-- A rational coordinate system on the abelianization, measured by the matrix of
its composite with the projection in the ambient basis. -/
def ControlledHorizontalCoordinates (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ)
    {m : ℕ} (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  InvSizeSpec.ControlledCount A C d ∧ InvSizeSpec.ControlledCount A C m ∧
    ∀ (i : Fin m) (j : Fin d),
      RationalEntryHeightAtMost (c (horizontalProjection N (B.basis j)) i)
        (InvSizeSpec.Q A C)

/-- The controlled subspace and coefficient conclusion of the horizontal lemma.
The bracket condition is stated on all lifts to the ambient algebra. -/
def HorizontalConclusion (B : AdaptedIntegralBasis M d) (A : ℝ) (C n s : ℕ)
    (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) : Prop :=
  ∃ (W : Submodule ℝ (HorizontalSpace N)) (m : ℕ)
    (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)),
    ControlledHorizontalCoordinates B A C c ∧
    InvSizeSpec.ControlledSubspace A C (W.map c.toLinearMap) ∧
    (∀ β : MultiIndex r k, 0 < totalDegree β.val →
      InvSizeSpec.RjInQuotient A C n (totalDegree β.val) (W.map c.toLinearMap)
        (c (horizontalProjection N (p.coefficient β)))) ∧
    ∀ X : Fin s → N.Algebra, (∀ j, horizontalProjection N (X j) ∈ W) →
      η (leftNestedBracket N s X) = 0

/-- The central factorization conclusion with a rational connected middle subgroup.
The parameter `T` is the Lie algebra of the prescribed central subgroup. -/
def CentralFactorization (B : AdaptedIntegralBasis M d) (A : ℝ) (C n : ℕ)
    (g : (Fin r → ℝ) → N.G) {T : Submodule ℝ N.Algebra} (ξ : T →ₗ[ℝ] ℝ) : Prop :=
  ∃ (H : Subgroup N.G) (ε u γ : AdaptedPolynomial M.toFilteredLieGroup r),
    B.subgroupHeightAtMost H (InvSizeSpec.Q A C) ∧
    SmoothAtScale B A C n ε ∧ RationalPolynomial B A C γ ∧
    (∀ x, g x = ε.eval x * u.eval x * γ.eval x) ∧
    (∀ x, u.eval x ∈ H) ∧
    (∀ Z : T, N.exp (Z : N.Algebra) ∈ H → ξ Z = 0) ∧
    (g 0 = 1 → ε.eval 0 = 1 ∧ u.eval 0 = 1 ∧ γ.eval 0 = 1)

namespace Types

def totalDegreeType := type_of% @totalDegree
def multiIndexType := type_of% @MultiIndex
def monomialType := type_of% @monomial
def adaptedPolynomialType.{a, b} := type_of% @AdaptedPolynomial.{a, b}
def logPolynomialType.{a, b} := type_of% @AdaptedPolynomial.logPolynomial.{a, b}
def evalType.{a, b} := type_of% @AdaptedPolynomial.eval.{a, b}
def isAdaptedType.{a, b} := type_of% @IsAdapted.{a, b}
def smoothAtScaleType.{a, b} := type_of% @SmoothAtScale.{a, b}
def rationalPolynomialType.{a, b} := type_of% @RationalPolynomial.{a, b}
def integralFrequencyType.{a, b} := type_of% @IntegralFrequency.{a, b}
def isRationalCentralSpaceType.{a, b} := type_of% @IsRationalCentralSpace.{a, b}
def hasVerticalFrequencyType.{a, b} := type_of% @HasVerticalFrequency.{a, b}
def horizontalSpaceType.{a, b} := type_of% @HorizontalSpace.{a, b}
def horizontalProjectionType.{a, b} := type_of% @horizontalProjection.{a, b}
def horizontalLayerType.{a, b} := type_of% @horizontalLayer.{a, b}
def leftNestedBracketType.{a, b} := type_of% @leftNestedBracket.{a, b}
def topCharacterWeightType.{a, b} := type_of% @topCharacterWeight.{a, b}
def controlledHorizontalCoordinatesType.{a, b} := type_of% @ControlledHorizontalCoordinates.{a, b}
def horizontalConclusionType.{a, b} := type_of% @HorizontalConclusion.{a, b}
def centralFactorizationType.{a, b} := type_of% @CentralFactorization.{a, b}

/-- The value binding for the shared structure type. -/
def adaptedPolynomialValue.{a, b} : adaptedPolynomialType.{a, b} :=
  @AdaptedPolynomial.{a, b}

end Types

end

end LocalUniformity.InvPolySpec
