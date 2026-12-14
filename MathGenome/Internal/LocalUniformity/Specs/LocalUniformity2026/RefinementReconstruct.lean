import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RefinementPrepare

namespace LocalUniformity.RefinementReconstructSpec

open StateSpec FiberSpec VerticalSpec VerticalProductSpec MiddleGluingSpec RefinementPrepareSpec

universe u v
noncomputable section

variable {G G' : NilpotentLieGroup.{u,v}} {k l d f Q₀ M R : ℕ}
  {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
  {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
  {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
  {A : Family T B F a Q₀} {L : Cover A} {B' : AdaptedIntegralBasis X' f}
  {g' : X'.AdaptedPolynomial} {W : VerticalData A L B' g' M}

def Glued (w : Prepared W R) (S : Finset ℕ) (Q : ℝ) : Prop :=
  S ⊆ W.labels.image Subtype.val ∧ T.P / Q ≤ (S.card : ℝ) ∧
  ∃ g₀ : ℝ → w.gluingModel.group.G, w.targetMiddle.Contains g₀ ∧
    ∀ p ∈ S, ∃ u σ : ℝ → w.gluingModel.group.G,
      w.targetMiddle.Contains u ∧ w.targetMiddle.Contains σ ∧
      w.targetBasis.smoothOn u (gridInterval (T.V / T.P)) Q ∧
      w.targetBasis.denominatorAtMost σ Q ∧
      w.middle p = u * restrictGrid p (w.residues p) g₀ * σ

def firstProjection (A : Family T B F a Q₀) :
    (A.model.H.G × G'.G) →* G.G :=
  A.model.incl.comp (MonoidHom.fst _ _)

/-- Dimension of the Lie algebra of a connected subgroup. -/
def subgroupDimension {H : NilpotentLieGroup.{u,v}} (K : Subgroup H.G) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (H.exp ⁻¹' (K : Set H.G)))

structure Reconstructed (w : Prepared W R) (S : Finset ℕ) (N : ℕ) where
  labels : Finset ↑T.labels
  retained : ∀ p ∈ labels, p.val ∈ S
  count : T.P / (N : ℝ) ≤ (labels.card : ℝ)
  model : SubgroupModel X B N
  layers : ∀ i, (model.Y.layer i).map model.incl =
    (W.subgroup ⊓ (W.Z.layer i).prod (X'.layer i)).map (firstProjection (G' := G') A)
  K : Subgroup model.H.G
  normal : K.Normal
  rationalK : IsRationalSubgroup model.Y.lattice K
  heightK : B.subgroupHeightAtMost (K.map model.incl) N
  kernel_eq : K.map model.incl =
    (W.subgroup ⊓ w.projection.ker).map (firstProjection (G' := G') A)
  dimension_drop : subgroupDimension K < subgroupDimension A.K
  β : model.Y.AdaptedPolynomial
  h : ↑labels → model.Y.AdaptedPolynomial
  E : ↑labels → X.AdaptedPolynomial
  γ : ↑labels → X.AdaptedPolynomial
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_le : denominator ≤ N
  smooth : ∀ p, B.smoothOn (FilteredLieGroup.AdaptedPolynomial.eval (E p)) (gridInterval (T.V / T.P)) N
  rational : ∀ p, NormalSublatticeSpec.CoefficientGrid B.basis denominator (γ p)
  projects : ∀ p m, @QuotientGroup.mk' _ _ K normal ((FilteredLieGroup.AdaptedPolynomial.eval (h p)) m) =
    @QuotientGroup.mk' _ _ K normal (FilteredLieGroup.AdaptedPolynomial.eval β (gridSubstitution T p.val m))
  product_eq : ∀ p m, (FilteredLieGroup.AdaptedPolynomial.eval (A.E p.val)) m * A.model.incl ((FilteredLieGroup.AdaptedPolynomial.eval (A.h p.val)) m) *
      (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p.val)) m = (FilteredLieGroup.AdaptedPolynomial.eval (E p)) m * model.incl ((FilteredLieGroup.AdaptedPolynomial.eval (h p)) m) * (FilteredLieGroup.AdaptedPolynomial.eval (γ p)) m

/-- Pointwise reconstruction after preserving-middle gluing, on the original grids. -/
def reconstructStatement : Prop :=
  ∀ k l : ℕ, ∃ C : ℕ,
  ∀ {G G' : NilpotentLieGroup.{u,v}} {d f Q₀ M R H : ℕ}
    {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
    {A : Family T B F a Q₀} {L : Cover A} {B' : AdaptedIntegralBasis X' f}
    {g' : X'.AdaptedPolynomial} {W : VerticalData A L B' g' M}
    (w : Prepared W R) (S : Finset ℕ) (Q : ℝ),
    Glued w S Q → 1 ≤ H → Q₀ ≤ H → M ≤ H → R ≤ H → Q ≤ H →
    ChartSpec.RationalBasis B.basis H → T.P / (H : ℝ) ≤ (S.card : ℝ) →
    Nonempty (Reconstructed w S (GridsSpec.budget (d + f) H C))

end
end LocalUniformity.RefinementReconstructSpec
