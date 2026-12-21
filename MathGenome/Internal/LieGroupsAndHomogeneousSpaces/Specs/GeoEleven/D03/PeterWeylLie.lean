import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HilbertSplitting
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.RegularIsotypes
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.BochnerTranslations

namespace Specs.GeoEleven.D03.PeterWeylLie

open _root_.AN06.Groups
open _root_.GeoEleven.D03.BochnerTranslations (leftRegular)
open BochnerTranslations (HaarL2 continuousToL2)
open CompactHarmonics (continuousCoefficient)
open ComplexActions (HilbertDecomposition isotypicSubspace)
open MatrixBlockAction (HilbertDual contragredient matrixBlock columnBlock)
open RegularIsotypes (IsOrthogonalCopies coordinate)
open scoped ContDiff Manifold

universe e u v w

section LieGroup

variable {E : Type e} {G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [CompactSpace G]

/-- Any choice of one unitary model and orthonormal basis per irreducible class
gives smooth coefficients, uniform density, and the normalized Hilbert basis. -/
def coefficientTheorem (hG : LieGroups.RealLieGroupValue E G) : Prop :=
  letI : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  ∀ (V : UnitaryDual G → Type v)
    [_nV : ∀ p, NormedAddCommGroup (V p)] [_iV : ∀ p, InnerProductSpace ℂ (V p)]
    (d : UnitaryDual G → ℕ) (ρ : ∀ p, UnitaryRepresentation G (V p))
    (b : ∀ p, OrthonormalBasis (Fin (d p)) ℂ (V p)),
    (∀ p, UnitarilyEquivalent (fun g x => ρ p g x) p.representation.act) →
    let m := fun a : Σ p : UnitaryDual G, Fin (d p) × Fin (d p) =>
      continuousCoefficient (ρ a.1) (b a.1) a.2.1 a.2.2
    (∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (m a : G → ℂ)) ∧
    Dense (Submodule.span ℂ (Set.range m) : Set C(G, ℂ)) ∧
    ∃ B : HilbertBasis (Σ p : UnitaryDual G, Fin (d p) × Fin (d p)) ℂ (HaarL2 G ℂ),
      ∀ a, B a = continuousToL2 G ℂ ((Real.sqrt (d a.1 : ℝ) : ℂ) • m a)

/-- The splitting is internal, orthogonal, and exhaustive in Hilbert norm. -/
def hilbertSumTheorem (_hG : LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) : Prop :=
  Nonempty (HilbertDecomposition ρ)

/-- The scalar left isotype for the dual action is the entire coefficient block.
Its columns are mutually orthogonal equivariant copies of the dual action. -/
def scalarIsotypeTheorem (hG : LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V) : Prop :=
  letI : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  ρ.IsIrreducible →
    ∃ hdual : (contragredient ρ).IsIrreducible,
      let left : UnitaryRepresentation G (HaarL2 G ℂ) := leftRegular
      let S := isotypicSubspace left (contragredient ρ) hdual
      S = matrixBlock ρ b ∧ FiniteDimensional ℂ S ∧ Module.finrank ℂ S = d ^ 2 ∧
      ∃ T : Fin d → HilbertDual V →ₗᵢ[ℂ] HaarL2 G ℂ,
        IsOrthogonalCopies (contragredient ρ) left S T ∧
        ∀ j, (T j).toLinearMap.range = columnBlock ρ b j

/-- An isotype specified by any finite-dimensional irreducible action is obtained
from the matrix coefficients of its contragredient. -/
def scalarIsotypeOfTheorem (hG : LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (σ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V) : Prop :=
  letI : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  ∀ hσ : σ.IsIrreducible,
    let left : UnitaryRepresentation G (HaarL2 G ℂ) := leftRegular
    let S := isotypicSubspace left σ hσ
    (∃ c : OrthonormalBasis (Fin d) ℂ (HilbertDual V), S = matrixBlock (contragredient σ) c) ∧
    FiniteDimensional ℂ S ∧ Module.finrank ℂ S = d ^ 2 ∧
    ∃ T : Fin d → V →ₗᵢ[ℂ] HaarL2 G ℂ, IsOrthogonalCopies σ left S T

/-- The vector-valued left isotype has the corresponding scalar block in each
coordinate and multiplicity indexed by a column and a coefficient-space coordinate. -/
def vectorIsotypeTheorem (hG : LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V)
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}
    (c : OrthonormalBasis (Fin n) ℂ W) : Prop :=
  letI : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  letI : FiniteDimensional ℂ W := c.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace W := FiniteDimensional.complete ℂ W
  ρ.IsIrreducible →
    ∃ hdual : (contragredient ρ).IsIrreducible,
      let left : UnitaryRepresentation G (HaarL2 G W) := leftRegular
      let S := isotypicSubspace left (contragredient ρ) hdual
      (∀ F, F ∈ S ↔ ∀ k, coordinate c k F ∈ matrixBlock ρ b) ∧
      (∃ T : Fin d × Fin n → HilbertDual V →ₗᵢ[ℂ] HaarL2 G W,
        IsOrthogonalCopies (contragredient ρ) left S T) ∧
      FiniteDimensional ℂ S ∧
      ∀ F ∈ S, ∃! f : C(G, W), continuousToL2 G W f = F ∧
        ∀ k : Fin n, (⟨fun g => inner ℂ (c k) (f g),
          (innerSL ℂ (c k)).continuous.comp f.continuous⟩ : C(G, ℂ)) ∈
          Submodule.span ℂ (Set.range fun p : Fin d × Fin d =>
            continuousCoefficient ρ b p.1 p.2)

end LieGroup

def coefficientsType : Prop :=
  ∀ {E : Type e} {G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G]
    (hG : LieGroups.RealLieGroupValue E G), coefficientTheorem.{e,u,v} hG

def hilbertSumType : Prop :=
  ∀ {E : Type e} {G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G]
    (hG : LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V), hilbertSumTheorem hG ρ

def scalarLeftIsotypeType : Prop :=
  ∀ {E : Type e} {G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G]
    (hG : LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V), scalarIsotypeTheorem hG ρ b

def scalarLeftIsotypeOfType : Prop :=
  ∀ {E : Type e} {G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G]
    (hG : LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V), scalarIsotypeOfTheorem hG ρ b

def vectorLeftIsotypeType : Prop :=
  ∀ {E : Type e} {G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G]
    (hG : LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V)
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}
    (c : OrthonormalBasis (Fin n) ℂ W), vectorIsotypeTheorem hG ρ b c


end Specs.GeoEleven.D03.PeterWeylLie
