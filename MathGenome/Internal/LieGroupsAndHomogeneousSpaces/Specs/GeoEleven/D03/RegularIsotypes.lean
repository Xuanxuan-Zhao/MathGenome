import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.MatrixBlockAction

namespace Specs.GeoEleven.D03.RegularIsotypes

open _root_.AN06.Groups MeasureTheory InnerProductSpace
open BochnerTranslations
open MatrixBlockAction
open ComplexActions (isotypicSubspace)

noncomputable section

variable {G V W : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The action on the dense subspace of continuous representatives specifies left translation. -/
def IsLeftRegular (left : UnitaryRepresentation G (HaarL2 G W)) : Prop :=
  ∀ (a : G) (f : C(G, W)), left a (continuousToL2 G W f) =
    continuousToL2 G W (f.comp ⟨fun x => a⁻¹ * x, continuous_const.mul continuous_id⟩)

/-- The action on the dense subspace of continuous representatives specifies right translation. -/
def IsRightRegular (right : UnitaryRepresentation G (HaarL2 G W)) : Prop :=
  ∀ (a : G) (f : C(G, W)), right a (continuousToL2 G W f) =
    continuousToL2 G W (f.comp ⟨fun x => x * a, continuous_id.mul continuous_const⟩)

/-- The actual Haar regular isotypes are exactly the full matrix block. -/
def scalarIsotypesFor {d : ℕ} (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin d) ℂ V) : Prop :=
  letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  ∀ (h : ρ.IsIrreducible) (left right : UnitaryRepresentation G (HaarL2 G ℂ)),
    IsLeftRegular left → IsRightRegular right →
    (∀ hdual : (contragredient ρ).IsIrreducible,
      isotypicSubspace left (contragredient ρ) hdual = matrixBlock ρ b) ∧
    isotypicSubspace right ρ h = matrixBlock ρ b

def scalarIsotypes : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V), scalarIsotypesFor ρ b

/-- Take the scalar L² class of a coordinate in the chosen orthonormal basis. -/
def coordinate {n : ℕ} (c : OrthonormalBasis (Fin n) ℂ W) (k : Fin n) :
    HaarL2 G W →L[ℂ] HaarL2 G ℂ :=
  (innerSL ℂ (c k)).compLpL 2 (AN06.Groups.Haar.compactHaar G)

/-- Orthonormal coordinates identify Bochner L² with the finite Hilbert sum of scalar copies. -/
def coordinateDecompositionFor {n : ℕ} (c : OrthonormalBasis (Fin n) ℂ W) : Prop :=
  letI : FiniteDimensional ℂ W := c.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace W := FiniteDimensional.complete ℂ W
  ∃ U : HaarL2 G W ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n => HaarL2 G ℂ),
    (∀ F k, U F k = coordinate c k F) ∧
    ∀ (leftW : UnitaryRepresentation G (HaarL2 G W))
      (left : UnitaryRepresentation G (HaarL2 G ℂ)),
      IsLeftRegular leftW → IsLeftRegular left →
      ∀ a F k, U (leftW a F) k = left a (U F k)

def coordinateDecomposition : Prop :=
  ∀ {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}
    (c : OrthonormalBasis (Fin n) ℂ W), coordinateDecompositionFor (G := G) c

/-- Assemble an ordered orthogonal family of isometric copies of one type. -/
def IsOrthogonalCopies {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {ι : Type*} (σ : UnitaryRepresentation G X) (τ : UnitaryRepresentation G Y)
    (S : Submodule ℂ Y) (T : ι → X →ₗᵢ[ℂ] Y) : Prop :=
  (∀ i a v, T i (σ a v) = τ a (T i v)) ∧
  (⨆ i, (T i).toLinearMap.range) = S ∧
  Pairwise fun i j => (T i).toLinearMap.range ≤ ((T j).toLinearMap.range)ᗮ

/-- The vector-valued isotype consists of the scalar block in every coordinate.
Its multiplicity is the number of orthogonal copies indexed by a column and a
coefficient-space coordinate. Each member has a unique continuous representative. -/
def vectorIsotypeFor {d n : ℕ} (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin d) ℂ V) (c : OrthonormalBasis (Fin n) ℂ W) : Prop :=
  letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  letI : FiniteDimensional ℂ W := c.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace W := FiniteDimensional.complete ℂ W
  ρ.IsIrreducible → ∀ hdual : (contragredient ρ).IsIrreducible,
  ∀ leftW : UnitaryRepresentation G (HaarL2 G W), IsLeftRegular leftW →
    let S := isotypicSubspace leftW (contragredient ρ) hdual
    (∀ F, F ∈ S ↔ ∀ k, coordinate c k F ∈ matrixBlock ρ b) ∧
    (∃ T : Fin d × Fin n → HilbertDual V →ₗᵢ[ℂ] HaarL2 G W,
      IsOrthogonalCopies (contragredient ρ) leftW S T) ∧
    FiniteDimensional ℂ S ∧
    ∀ F ∈ S, ∃! f : C(G, W), continuousToL2 G W f = F ∧
      ∀ k : Fin n, (⟨fun g => inner ℂ (c k) (f g),
        (innerSL ℂ (c k)).continuous.comp f.continuous⟩ : C(G, ℂ)) ∈
        Submodule.span ℂ (Set.range fun p : Fin d × Fin d =>
          CompactHarmonics.continuousCoefficient ρ b p.1 p.2)

def vectorIsotype : Prop :=
  ∀ {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {d n : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V)
    (c : OrthonormalBasis (Fin n) ℂ W), vectorIsotypeFor ρ b c

end
end Specs.GeoEleven.D03.RegularIsotypes
