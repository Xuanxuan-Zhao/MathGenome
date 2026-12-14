import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Vertical
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.VerticalProduct
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluing

namespace LocalUniformity.RefinementPrepareSpec

open StateSpec FiberSpec VerticalSpec VerticalProductSpec MiddleGluingSpec

universe u v

noncomputable section

variable {G G' : NilpotentLieGroup.{u,v}} {k l d f Q₀ : ℕ}
  {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
  {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
  {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
  {A : Family T B F a Q₀}

/-- The six polynomial factors in the vertical factorization, in the
original two filtered groups and in the original local grid variable. -/
structure Factors (H G' : NilpotentLieGroup.{u,v}) where
  left₁ : ℝ → H.G
  left₂ : ℝ → G'.G
  middle₁ : ℝ → H.G
  middle₂ : ℝ → G'.G
  right₁ : ℝ → H.G
  right₂ : ℝ → G'.G

def Factors.left {H G' : NilpotentLieGroup.{u,v}} (w : Factors H G') :
    ℝ → (productGroup H G').G := fun t => (w.left₁ t, w.left₂ t)

def Factors.middle {H G' : NilpotentLieGroup.{u,v}} (w : Factors H G') :
    ℝ → (productGroup H G').G := fun t => (w.middle₁ t, w.middle₂ t)

def Factors.right {H G' : NilpotentLieGroup.{u,v}} (w : Factors H G') :
    ℝ → (productGroup H G').G := fun t => (w.right₁ t, w.right₂ t)

/-- Pointwise output hypotheses of the vertical factorization, with the
original state and test and a common integral upper bound. -/
structure VerticalData (A : Family T B F a Q₀) (L : Cover A)
    (B' : AdaptedIntegralBasis X' f) (g' : X'.AdaptedPolynomial) (M : ℕ) where
  labels : Finset ↑T.labels
  Z : FilteredNilmanifold A.model.H k
  dim : ℕ
  basis : AdaptedIntegralBasis Z dim
  subgroup : Subgroup (A.model.H.G × G'.G)
  dim_le : dim ≤ d
  lattice_eq : Z.lattice = Intersection L
  filtration_eq : Z.toFilteredLieGroup = A.model.Y.toFilteredLieGroup
  inclusion : A.model.H.Algebra →ₗ[ℝ] G.Algebra
  inclusion_injective : Function.Injective inclusion
  inclusion_exp : ∀ z, G.exp (inclusion z) = A.model.incl (A.model.H.exp z)
  inclusion_height : ∀ i j, RationalEntryHeightAtMost
    (B.basis.repr (inclusion (basis.basis i)) j) M
  structure_height : basis.structureConstantsHeightAtMost M
  omission : ¬ A.K.prod (⊥ : Subgroup G'.G) ≤ subgroup
  subgroup_layers : ∀ i : ℕ,
    let Uᵢ := subgroup ⊓ (Z.layer i).prod (X'.layer i)
    IsRationalSubgroup (Z.lattice.prod X'.lattice) Uᵢ ∧
      ProductSubgroupHeight basis.basis B'.basis Uᵢ M
  factors : ↑T.labels → Factors A.model.H G'
  factors_spec : ∀ p ∈ labels,
    let w := factors p
    basis.smoothOn w.left₁ (gridInterval (T.V / T.P)) M ∧
    B'.smoothOn w.left₂ (gridInterval (T.V / T.P)) M ∧
    basis.denominatorAtMost w.right₁ M ∧ B'.denominatorAtMost w.right₂ M ∧
    Z.IsAdapted w.middle₁ ∧ X'.IsAdapted w.middle₂ ∧
    (∀ m, w.middle m ∈ subgroup) ∧
    ∀ m, (FilteredLieGroup.AdaptedPolynomial.eval (A.h p) m,
      FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T p m)) =
        w.left m * w.middle m * w.right m

/-- Bases of the individual coefficient subspaces expressed in the specified
ambient integral coordinates. -/
def GradedBasisBound {N : NilpotentLieGroup.{u,v}} {m n : ℕ}
    {Y : FilteredLieGroup N m} (U : GradedSubgroup Y)
    (b : Module.Basis (Fin n) ℝ N.Algebra) (R : ℝ) : Prop :=
  ∀ i : ℕ, ∃ (j : ℕ) (w : Module.Basis (Fin j) ℝ (U.space i)),
    ∀ s h, RationalEntryHeightAtMost (b.repr (w s : N.Algebra) h) R

open scoped Topology Manifold ContDiff

local instance productCharts (G H : NilpotentLieGroup.{u,v}) :
    ChartedSpace (G.Model × H.Model) (G.G × H.G) :=
  prodChartedSpace G.Model G.G H.Model H.G

local instance productLieGroup (G H : NilpotentLieGroup.{u,v}) :
    LieGroup (𝓘(ℝ, G.Model × H.Model)) (minSmoothness ℝ 3) (G.G × H.G) := by
  let := (productGroup G H).lieGroup
  exact LieGroup.of_le (n := ∞) (by simp)

/-- The quotient realization, the two product models, and the exact
projection data retained for lifting the gluing output. -/
structure Prepared {L : Cover A} {B' : AdaptedIntegralBasis X' f}
    {g' : X'.AdaptedPolynomial} {M : ℕ}
    (W : VerticalData A L B' g' M) (R : ℕ) where
  quotientGroup : NilpotentLieGroup.{u,v}
  quotientSpace : FilteredNilmanifold quotientGroup k
  quotientDim : ℕ
  quotientDim_le : quotientDim ≤ W.dim
  quotientBasis : AdaptedIntegralBasis quotientSpace quotientDim
  quotientEquiv : letI := A.normal
    quotientGroup.G ≃* (A.model.H.G ⧸ A.K)
  equiv_continuous : Continuous quotientEquiv
  equiv_symm_continuous : letI := A.normal
    Continuous quotientEquiv.symm
  quotientLattice : letI := A.normal
    quotientSpace.lattice.map quotientEquiv.toMonoidHom =
      W.Z.lattice.map (QuotientGroup.mk' A.K)
  quotientLayers : letI := A.normal
    ∀ i, (quotientSpace.layer i).map quotientEquiv.toMonoidHom =
      (W.Z.layer i).map (QuotientGroup.mk' A.K)
  quotientMap : A.model.H.G →* quotientGroup.G
  quotientMap_eq : letI := A.normal
    ∀ x, quotientEquiv (quotientMap x) = QuotientGroup.mk' A.K x
  quotientLieMap : A.model.H.Algebra →ₗ⁅ℝ⁆ quotientGroup.Algebra
  quotientExp : ∀ z, quotientMap (A.model.H.exp z) = quotientGroup.exp (quotientLieMap z)
  sourceBasis : AdaptedIntegralBasis
    (productSpace W.Z X' (le_max_left k l) (le_max_right k l)) (W.dim + f)
  targetBasis : AdaptedIntegralBasis
    (productSpace quotientSpace X' (le_max_left k l) (le_max_right k l)) (quotientDim + f)
  sourceIndices : Fin (W.dim + f) ≃ Fin W.dim ⊕ Fin f
  targetIndices : Fin (quotientDim + f) ≃ Fin quotientDim ⊕ Fin f
  sourceCoords : ∀ z i, sourceBasis.basis.repr z (sourceIndices.symm i) =
    Sum.elim (fun j => W.basis.basis.repr z.1 j) (fun j => B'.basis.repr z.2 j) i
  targetCoords : ∀ z i, targetBasis.basis.repr z (targetIndices.symm i) =
    Sum.elim (fun j => quotientBasis.basis.repr z.1 j) (fun j => B'.basis.repr z.2 j) i
  projection : (productGroup A.model.H G').G →* (productGroup quotientGroup G').G
  projection_eq : ∀ x, projection x = (quotientMap x.1, x.2)
  lieProjection : (productGroup A.model.H G').Algebra →ₗ⁅ℝ⁆
    (productGroup quotientGroup G').Algebra
  lieProjection_eq : ∀ z, lieProjection z = (quotientLieMap z.1, z.2)
  projection_exp : ∀ z, projection ((productGroup A.model.H G').exp z) =
    (productGroup quotientGroup G').exp (lieProjection z)
  projection_height : ∀ i j, RationalEntryHeightAtMost
    (targetBasis.basis.repr (lieProjection (sourceBasis.basis i)) j) R
  firstInclusion_height : ∀ i j, RationalEntryHeightAtMost
    (B.basis.repr (W.inclusion (sourceBasis.basis i).1) j) R
  sourceMiddle : GradedSubgroup
    (productSpace W.Z X' (le_max_left k l) (le_max_right k l)).toFilteredLieGroup
  targetMiddle : GradedSubgroup
    (productSpace quotientSpace X' (le_max_left k l) (le_max_right k l)).toFilteredLieGroup
  sourceMiddle_eq : ∀ i : ℕ, (sourceMiddle.space i : Set (productGroup A.model.H G').Algebra) =
    (productGroup A.model.H G').exp ⁻¹'
      ((W.subgroup ⊓ (W.Z.layer i).prod (X'.layer i) : Subgroup _) : Set _)
  targetMiddle_eq : ∀ i : ℕ, targetMiddle.space i =
    (sourceMiddle.space i).map lieProjection.toLinearMap
  sourceMiddle_basis : GradedBasisBound sourceMiddle sourceBasis.basis R
  targetMiddle_basis : GradedBasisBound targetMiddle targetBasis.basis R
  sourceStructure : sourceBasis.structureConstantsHeightAtMost R
  targetStructure : targetBasis.structureConstantsHeightAtMost R
  targetMiddle_height : targetMiddle.HeightAtMost targetBasis.basis R
  residues : ℕ → ℕ
  left : ℕ → ℝ → (productGroup quotientGroup G').G
  middle : ℕ → ℝ → (productGroup quotientGroup G').G
  right : ℕ → ℝ → (productGroup quotientGroup G').G
  restrict_factors : ∀ p ∈ W.labels,
    residues p.val = T.r p ∧
    left p.val = projection ∘ (W.factors p).left ∧
    middle p.val = projection ∘ (W.factors p).middle ∧
    right p.val = projection ∘ (W.factors p).right ∧
    sourceBasis.smoothOn (W.factors p).left (gridInterval (T.V / T.P)) R ∧
    sourceMiddle.Contains (W.factors p).middle ∧
    sourceBasis.denominatorAtMost (W.factors p).right R
  adapted_core : letI := A.normal
    (productSpace quotientSpace X' (le_max_left k l) (le_max_right k l)).IsAdapted
      (fun t => (quotientEquiv.symm (A.β t), FilteredLieGroup.AdaptedPolynomial.eval g' t))
  gluing_inputs : letI := A.normal
    ∀ p ∈ W.labels.image Subtype.val,
    p.Prime ∧ T.P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * T.P ∧
    1 ≤ residues p ∧ residues p ≤ p ∧
    targetBasis.smoothOn (left p) (gridInterval (T.V / T.P)) R ∧
    targetMiddle.Contains (middle p) ∧ targetBasis.denominatorAtMost (right p) R ∧
    restrictGrid p (residues p)
        (fun t => (quotientEquiv.symm (A.β t), FilteredLieGroup.AdaptedPolynomial.eval g' t)) =
      left p * middle p * right p

def Prepared.gluingModel {L : Cover A} {B' : AdaptedIntegralBasis X' f}
    {g' : X'.AdaptedPolynomial} {M R : ℕ}
    {W : VerticalData A L B' g' M} (w : Prepared W R) : Model.{u,v} (max k l) :=
  ⟨productGroup w.quotientGroup G',
    productSpace w.quotientSpace X' (le_max_left k l) (le_max_right k l),
    w.quotientDim + f, w.targetBasis, w.targetMiddle⟩

/-- Preparation with one fixed-depth budget. The label set is only reindexed
by prime value. The gluing interval, prime scale, and residues are unchanged. -/
def prepareStatement : Prop :=
  ∀ k l : ℕ, ∃ C : ℕ,
  ∀ {G G' : NilpotentLieGroup.{u,v}} {d f Q₀ M : ℕ}
    {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
    (A : Family T B F a Q₀) (L : Cover A) (B' : AdaptedIntegralBasis X' f)
    (g' : X'.AdaptedPolynomial) (W : VerticalData A L B' g' M),
    1 ≤ M → Q₀ ≤ M → B'.structureConstantsHeightAtMost M →
    T.P / (M : ℝ) ≤ (W.labels.card : ℝ) →
    let R := GridsSpec.budget (d + f) M C
    ∃ w : Prepared W R,
      w.gluingModel.dim ≤ d + f ∧
      T.P / (R : ℝ) ≤ ((W.labels.image Subtype.val).card : ℝ)

end

end LocalUniformity.RefinementPrepareSpec
