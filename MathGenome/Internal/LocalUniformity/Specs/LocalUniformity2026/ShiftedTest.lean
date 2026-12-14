import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import Mathlib.GroupTheory.Index

open scoped Manifold

namespace LocalUniformity.ShiftedTestSpec

universe u v
noncomputable section

/-- The test on right cosets, evaluated using a chosen representative. The
representative formula is asserted separately whenever the lattice maps into
the normal sublattice. -/
def shiftedTest {A G : Type v} [Group A] [Group G] (Δ : Subgroup A)
    (Γ : Subgroup G) (f : A →* G) (F : G ⧸ Γ → ℂ) (u y : G) :
    A ⧸ Δ → ℂ :=
  fun z => F (QuotientGroup.mk (u * f z.out * y))

def shiftedTestType.{w} := type_of% @shiftedTest.{w}

def representativeStatement : Prop :=
  ∀ {A G : Type v} [Group A] [Group G] (Δ : Subgroup A)
    (Γstar Γ Γplus : Subgroup G), Γstar ≤ Γ → Γ ≤ Γplus →
    (Γstar.subgroupOf Γplus).Normal →
    ∀ (f : A →* G), Δ ≤ Γstar.comap f →
    ∀ (F : G ⧸ Γ → ℂ) (u : G) (y : Γplus) (x : A),
      shiftedTest Δ Γ f F u y (QuotientGroup.mk x) =
        F (QuotientGroup.mk (u * f x * y))

def residueStatement : Prop :=
  ∀ {A G : Type v} [Group A] [Group G] (Δ : Subgroup A)
    (Γstar Γ Γplus : Subgroup G), Γstar ≤ Γ →
    ∀ (f : A →* G) (F : G ⧸ Γ → ℂ) (u : G) (y z : Γplus),
      (QuotientGroup.mk y : Γplus ⧸ Γstar.subgroupOf Γplus) = QuotientGroup.mk z →
      shiftedTest Δ Γ f F u y = shiftedTest Δ Γ f F u z

def indexStatement : Prop :=
  ∀ {G : Type v} [Group G] (H Γstar Γ : Subgroup G), Γstar ≤ Γ →
    Γstar.relIndex Γ ≠ 0 →
    (Γstar.subgroupOf H).relIndex (Γ.subgroupOf H) ≤ Γstar.relIndex Γ

def latticeIndexStatement : Prop :=
  ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
    (H Γstar Γ : Subgroup G), Γstar ≤ Γ → IsLattice Γstar → IsLattice Γ →
    Γstar.relIndex Γ ≠ 0 ∧
    (Γstar.subgroupOf H).relIndex (Γ.subgroupOf H) ≤ Γstar.relIndex Γ

def supStatement : Prop :=
  ∀ {A G : Type v} [Group A] [Group G] (Δ : Subgroup A) (Γ : Subgroup G)
    (f : A →* G) (F : G ⧸ Γ → ℂ) (u y : G) (S : ℝ),
    (∀ z, ‖F z‖ ≤ S) → ∀ z, ‖shiftedTest Δ Γ f F u y z‖ ≤ S

/-- Metric estimate for a realized subgroup with bounded inclusion in log
coordinates. The right decoration has no size hypothesis. -/
def lipschitzStatement : Prop :=
  ∀ s t k l : ℕ, ∃ C D : ℕ,
    ∀ (N P : NilpotentLieGroup.{u,v}) (d e M : ℕ)
      (X : FilteredNilmanifold N k) (Y : FilteredNilmanifold P l)
      (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e),
      N.lowerCentral (s + 1) = ⊥ → P.lowerCentral (t + 1) = ⊥ → 1 ≤ M →
      ChartSpec.RationalBasis B.basis M → ChartSpec.RationalBasis E.basis M →
      ∀ (Γstar Γplus : Subgroup N.G), Γstar ≤ X.lattice → X.lattice ≤ Γplus →
      (Γstar.subgroupOf Γplus).Normal →
      ∀ (f : P.G →* N.G) (A : (Fin e → ℝ) →L[ℝ] (Fin d → ℝ)),
        ‖A‖ ≤ (M : ℝ) →
        (∀ x, ChartSpec.logCoords B.basis (f x) = A (ChartSpec.logCoords E.basis x)) →
        Y.lattice ≤ Γstar.comap f →
        ∀ (u : N.G), ‖ChartSpec.logCoords B.basis u‖ ≤ (M : ℝ) →
        ∀ (F : X.Quotient → ℂ) (L : ℝ), 0 ≤ L →
        (∀ x z, ‖F x - F z‖ ≤ L * B.quotientDistance x z) →
        ∀ (y : Γplus) (x z : Y.Quotient),
          ‖shiftedTest Y.lattice X.lattice f F u y x -
            shiftedTest Y.lattice X.lattice f F u y z‖ ≤
            L * (ChainMetricSpec.budget d M C * ChainMetricSpec.budget (e + d) M D) *
              E.quotientDistance x z

/-- Supply the model for the actual intersection lattice from the grids of
the sublattice in the original ambient coordinates. The subgroup is the
exponential of the given rational Lie subalgebra. -/
def fromGridsStatement : Prop :=
  ∀ s k : ℕ, ∃ C₀ C₁ C₂ C₃ : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d) (S : LieSubalgebra ℝ N.Algebra)
      (e : ℕ) (a : Module.Basis (Fin e) ℝ S)
      (Γstar Γplus : Subgroup N.G) (inner outer : ℕ),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M) →
      Γstar ≤ X.lattice → X.lattice ≤ Γplus → (Γstar.subgroupOf Γplus).Normal →
      inner ≤ M → outer ≤ M → GridsSpec.HasLogarithmicGrids B.basis Γstar outer inner →
      let K₀ := GridsSpec.budget d M C₀
      let K₁ := max K₀ (RationalOpsSpec.sumBound d (M * K₀))
      let K₂ := GridsSpec.budget d K₁ C₁
      let K := max M (max K₂ ((e + 1)^3 * M * K₂^2))
      ∃ (H : Subgroup N.G) (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (f : P.G ≃* H) (E : AdaptedIntegralBasis Y e),
        (H : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
        IsRationalSubgroup Γstar H ∧
        Y.lattice.map f.toMonoidHom = Γstar.subgroupOf H ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (X.layer i).subgroupOf H) ∧
        ChartSpec.RationalBasis E.basis K₂ ∧
        let j := H.subtype.comp f.toMonoidHom
        ∀ (u : N.G), ‖ChartSpec.logCoords B.basis u‖ ≤ (M : ℝ) →
        ∀ (F : X.Quotient → ℂ) (L : ℝ), 0 ≤ L →
        (∀ x z, ‖F x - F z‖ ≤ L * B.quotientDistance x z) →
        ∀ (y : Γplus) (x z : Y.Quotient),
          ‖shiftedTest Y.lattice X.lattice j F u y x -
            shiftedTest Y.lattice X.lattice j F u y z‖ ≤
            L * (ChainMetricSpec.budget d K C₂ * ChainMetricSpec.budget (e + d) K C₃) *
              E.quotientDistance x z

end
end LocalUniformity.ShiftedTestSpec
