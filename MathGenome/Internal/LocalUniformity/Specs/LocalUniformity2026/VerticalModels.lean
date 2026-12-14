import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.State
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids

open scoped commutatorElement

namespace LocalUniformity.VerticalModelsSpec

universe u v

/-- The original state group with its recorded layers and intersection lattice. -/
structure IntrinsicModel {G : NilpotentLieGroup.{u,v}} {k d M : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    (A : StateSpec.SubgroupModel X B M) (Γstar : Subgroup G.G) (Q : ℕ) where
  Y : FilteredNilmanifold A.H k
  dim : ℕ
  basis : AdaptedIntegralBasis Y dim
  dim_le : dim ≤ d
  lattice_eq : Y.lattice = Γstar.comap A.incl
  filtration_eq : Y.toFilteredLieGroup = A.Y.toFilteredLieGroup
  nilpotence : A.H.lowerCentral (k + 1) = ⊥
  rationalBasis : ChartSpec.RationalBasis basis.basis Q
  inclLie : A.H.Algebra →ₗ⁅ℝ⁆ G.Algebra
  incl_exp : ∀ x, G.exp (inclLie x) = A.incl (A.H.exp x)
  incl_height : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (inclLie (basis.basis i)) j) Q

/-- A quotient with the image lattice, image layers and central fibre.
The grids describe the full period lattice in central coordinates. -/
structure QuotientModel {H : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {Y : FilteredNilmanifold H k} (B : AdaptedIntegralBasis Y d)
    (U V : Subgroup H.G) (Q : ℕ) where
  R : NilpotentLieGroup.{u,v}
  Z : FilteredNilmanifold R k
  dim : ℕ
  basis : AdaptedIntegralBasis Z dim
  dim_le : dim ≤ d
  nilpotence : R.lowerCentral (k + 1) = ⊥
  rationalBasis : ChartSpec.RationalBasis basis.basis Q
  proj : H.G →* R.G
  continuous_proj : Continuous proj
  surjective_proj : Function.Surjective proj
  ker_proj : proj.ker = V
  lattice_eq : Z.lattice = Y.lattice.map proj
  layers_eq : ∀ j, Z.layer j = (Y.layer j).map proj
  projLie : H.Algebra →ₗ⁅ℝ⁆ R.Algebra
  sectionLie : R.Algebra →ₗ[ℝ] H.Algebra
  proj_exp : ∀ x, proj (H.exp x) = R.exp (projLie x)
  rightInverse : Function.RightInverse sectionLie projLie
  proj_layer : ∀ j x, x ∈ Y.lieLayer j → projLie x ∈ Z.lieLayer j
  section_layer : ∀ j x, x ∈ Z.lieLayer j → sectionLie x ∈ Y.lieLayer j
  proj_height : ∀ i j, RationalEntryHeightAtMost (basis.basis.repr (projLie (B.basis i)) j) Q
  section_height : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (sectionLie (basis.basis i)) j) Q
  centralSpace : Submodule ℝ R.Algebra
  centralSpace_eq : (centralSpace : Set R.Algebra) = R.exp ⁻¹' (↑(U.map proj) : Set R.G)
  central_lie : ∀ (x : centralSpace) (y : R.Algebra), ⁅(x : R.Algebra), y⁆ = 0
  central : U.map proj ≤ Subgroup.center R.G
  rationalCentral : IsRationalSubgroup Z.lattice (U.map proj)
  centralDim : ℕ
  centralBasis : Module.Basis (Fin centralDim) ℝ centralSpace
  centralDim_le : centralDim ≤ dim
  central_height : ∀ i j,
    RationalEntryHeightAtMost (basis.basis.repr (centralBasis i : R.Algebra) j) Q
  periods_eq : Z.lattice ⊓ U.map proj = (Y.lattice ⊓ U).map proj
  periodGrids : ∃ inner outer : ℕ, 0 < inner ∧ 0 < outer ∧ inner ≤ Q ∧ outer ≤ Q ∧
    (∀ x ∈ GridsSpec.Grid centralDim inner,
      R.exp (centralBasis.equivFun.symm x : centralSpace) ∈ Z.lattice) ∧
    ∀ x, R.exp (centralBasis.equivFun.symm x : centralSpace) ∈ Z.lattice →
      x ∈ GridsSpec.DenominatorGrid centralDim outer

/-- The relative central series starting at the given state subgroup. -/
structure CentralTower {H : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {Y : FilteredNilmanifold H k} (B : AdaptedIntegralBasis Y d)
    (K : Subgroup H.G) (Q : ℕ) where
  group : ℕ → Subgroup H.G
  initial : group 0 = K
  next : ∀ i, group (i + 1) = ⁅(⊤ : Subgroup H.G), group i⁆
  last : group k = ⊥
  normal : ∀ i, (group i).Normal
  decreasing : Antitone group
  ideal : ℕ → LieIdeal ℝ H.Algebra
  exp_ideal : ∀ i, (group i : Set H.G) = H.exp '' (ideal i : Set H.Algebra)
  rational : ∀ i ≤ k, IsRationalSubgroup Y.lattice (group i)
  idealBasis : ∀ i ≤ k, ∃ (r : ℕ) (a : Module.Basis (Fin r) ℝ (ideal i)),
    r ≤ d ∧ ∀ p j, RationalEntryHeightAtMost (B.basis.repr (a p : H.Algebra) j) Q
  quotient : ∀ i : Fin k, QuotientModel B (group i) (group (i + 1)) Q

/-- The depth of the height budget depends only on the filtration degree. -/
def modelsStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℕ,
    ∀ (G : NilpotentLieGroup.{u,v}) (d M : ℕ)
      (X Xstar : FilteredNilmanifold G k) (B : AdaptedIntegralBasis X d)
      (Bs : AdaptedIntegralBasis Xstar d)
      (A : StateSpec.SubgroupModel X B M) (K : Subgroup A.H.G),
      K.Normal → IsRationalSubgroup A.Y.lattice K →
      B.subgroupHeightAtMost (K.map A.incl) M →
      1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ChartSpec.RationalBasis Bs.basis M → GridsSpec.BoundedChange B.basis Bs.basis M →
      ∃ D : IntrinsicModel A Xstar.lattice (GridsSpec.budget d M C),
        Nonempty (CentralTower D.basis K (GridsSpec.budget d M C))

end LocalUniformity.VerticalModelsSpec
