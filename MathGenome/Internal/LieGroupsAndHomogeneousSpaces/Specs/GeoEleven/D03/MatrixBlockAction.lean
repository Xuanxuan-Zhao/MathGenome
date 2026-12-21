import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHarmonics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.BochnerTranslations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Specs.GeoEleven.D03.MatrixBlockAction

open _root_.AN06.Groups MeasureTheory
open BochnerTranslations renaming HaarL2 → L2
open InnerProductSpace
open scoped ComplexConjugate

noncomputable section

variable {G V W : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The dual with its usual operator norm and the Hermitian product transported by Riesz. -/
def HilbertDual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] := StrongDual ℂ V
  deriving NormedAddCommGroup, NormedSpace ℂ, CompleteSpace

def riesz [CompleteSpace V] : V ≃ₗᵢ⋆[ℂ] HilbertDual V := toDual ℂ V

instance [CompleteSpace V] : InnerProductSpace ℂ (HilbertDual V) where
  inner x y := inner ℂ (riesz.symm y : V) (riesz.symm x)
  norm_sq_eq_re_inner x := by rw [← (riesz (V := V)).symm.norm_map x, @norm_sq_eq_re_inner ℂ]
  conj_inner_symm x y := inner_conj_symm _ _
  add_left x y z := by rw [map_add, inner_add_right]
  smul_left x y c := by rw [map_smulₛₗ, inner_smul_right]

/-- The contragredient, implemented by conjugating the action by the antiunitary Riesz map. -/
def contragredient [CompleteSpace V] (ρ : UnitaryRepresentation G V) :
    UnitaryRepresentation G (HilbertDual V) where
  toMonoidHom :=
    { toFun := fun g => (riesz (V := V)).symm.trans ((ρ g).trans (riesz (V := V)))
      map_one' := by
        ext x
        change riesz (ρ.toMonoidHom 1 (riesz.symm x)) = x
        rw [map_one]
        exact riesz.apply_symm_apply x
      map_mul' := by
        intro a b
        ext x
        change riesz (ρ.toMonoidHom (a * b) (riesz.symm x)) =
          riesz (ρ.toMonoidHom a (riesz.symm (riesz (ρ.toMonoidHom b (riesz.symm x)))))
        rw [LinearIsometryEquiv.symm_apply_apply, map_mul]
        rfl }
  continuous_orbit x := riesz.continuous.comp (ρ.continuous_orbit (riesz.symm x))

def functional (ℓ : HilbertDual V) : StrongDual ℂ V := ℓ

def contragredientFormulaFor : Prop :=
  ∀ [CompleteSpace V] (ρ : UnitaryRepresentation G V) (a : G) (ℓ : HilbertDual V) (v : V),
    functional (contragredient ρ a ℓ) v = functional ℓ (ρ a⁻¹ v)

def contragredientIrreducibleFor : Prop :=
  ∀ [CompleteSpace V] (ρ : UnitaryRepresentation G V),
    ρ.IsIrreducible → (contragredient ρ).IsIrreducible

def contragredientEquivalentFor : Prop :=
  ∀ [CompleteSpace V] [CompleteSpace W] (ρ : UnitaryRepresentation G V)
    (σ : UnitaryRepresentation G W), ρ.Equivalent σ →
    (contragredient ρ).Equivalent (contragredient σ)

def contragredientInvolutiveFor : Prop :=
  ∀ [CompleteSpace V] (ρ : UnitaryRepresentation G V),
    ρ.Equivalent (contragredient (contragredient ρ))

section Blocks

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
  (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V)

local notation "toL2" => BochnerTranslations.continuousToL2 G ℂ

def coefficientClass (i j : Fin d) : L2 G ℂ :=
  toL2 (CompactHarmonics.continuousCoefficient ρ b i j)

def normalizedCoefficient (i j : Fin d) : L2 G ℂ :=
  (Real.sqrt (d : ℝ) : ℂ) • coefficientClass ρ b i j

def matrixBlock : Submodule ℂ (L2 G ℂ) :=
  Submodule.span ℂ (Set.range fun p : Fin d × Fin d => coefficientClass ρ b p.1 p.2)

def columnBlock (j : Fin d) : Submodule ℂ (L2 G ℂ) :=
  Submodule.span ℂ (Set.range fun i => normalizedCoefficient ρ b i j)

def rowBlock (i : Fin d) : Submodule ℂ (L2 G ℂ) :=
  Submodule.span ℂ (Set.range fun j => normalizedCoefficient ρ b i j)

/-- The normalized coefficient of a linear functional and a vector as a continuous function. -/
def coefficientFunction (ℓ : StrongDual ℂ V) (v : V) : C(G, ℂ) :=
  (Real.sqrt (d : ℝ) : ℂ) • ⟨fun g => ℓ (ρ g v), ℓ.continuous.comp (ρ.continuous_orbit v)⟩

def normalizedCoefficientsOrthonormalFor : Prop :=
  ρ.IsIrreducible → Orthonormal ℂ (fun p : Fin d × Fin d => normalizedCoefficient ρ b p.1 p.2)

def matrixBlockFinrankFor : Prop :=
  ρ.IsIrreducible → Module.finrank ℂ (matrixBlock ρ b) = d ^ 2

def columnDecompositionFor : Prop :=
  ρ.IsIrreducible →
    (⨆ j, columnBlock ρ b j) = matrixBlock ρ b ∧
    Pairwise fun j k => columnBlock ρ b j ≤ (columnBlock ρ b k)ᗮ

def rowDecompositionFor : Prop :=
  ρ.IsIrreducible →
    (⨆ i, rowBlock ρ b i) = matrixBlock ρ b ∧
    Pairwise fun i k => rowBlock ρ b i ≤ (rowBlock ρ b k)ᗮ

/-- A column is an isometric copy of the dual for left translation. -/
def columnCopyFor : Prop :=
  letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  ρ.IsIrreducible →
    ∀ (left : UnitaryRepresentation G (L2 G ℂ)),
      (∀ (a : G) (f : C(G, ℂ)), left a (toL2 f) =
        toL2 (f.comp ⟨fun x => a⁻¹ * x, continuous_const.mul continuous_id⟩)) →
      ∀ j : Fin d, ∃ T : HilbertDual V →ₗᵢ[ℂ] L2 G ℂ,
        T.toLinearMap.range = columnBlock ρ b j ∧
        (∀ ℓ, T ℓ = toL2 (coefficientFunction (d := d) ρ (functional ℓ) (b j))) ∧
        (∀ a ℓ, T (contragredient ρ a ℓ) = left a (T ℓ))

/-- A row is an isometric copy of the original representation for right translation. -/
def rowCopyFor : Prop :=
  ρ.IsIrreducible →
    ∀ (right : UnitaryRepresentation G (L2 G ℂ)),
      (∀ (a : G) (f : C(G, ℂ)), right a (toL2 f) =
        toL2 (f.comp ⟨fun x => x * a, continuous_id.mul continuous_const⟩)) →
      ∀ i : Fin d, ∃ T : V →ₗᵢ[ℂ] L2 G ℂ,
        T.toLinearMap.range = rowBlock ρ b i ∧
        (∀ v, T v = toL2 (coefficientFunction (d := d) ρ (innerSL ℂ (b i)) v)) ∧
        (∀ a v, T (ρ a v) = right a (T v))

end Blocks

def contragredientFormula : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  contragredientFormulaFor (G := G) (V := V)

def contragredientIrreducible : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  contragredientIrreducibleFor (G := G) (V := V)

def contragredientEquivalent : Prop :=
  ∀ {G V W : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W],
  contragredientEquivalentFor (G := G) (V := V) (W := W)

def contragredientInvolutive : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  contragredientInvolutiveFor (G := G) (V := V)

def normalizedCoefficientsOrthonormal : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V},
  normalizedCoefficientsOrthonormalFor ρ b

def matrixBlockFinrank : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V},
  matrixBlockFinrankFor ρ b

def columnDecomposition : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V},
  columnDecompositionFor ρ b

def rowDecomposition : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V},
  rowDecompositionFor ρ b

def columnCopy : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V},
  columnCopyFor ρ b

def rowCopy : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V},
  rowCopyFor ρ b

set_option linter.checkUnivs false in
def hilbertDualType := type_of% (@HilbertDual)
set_option linter.checkUnivs false in
def contragredientType := type_of% (@contragredient)
set_option linter.checkUnivs false in
def matrixBlockType := type_of% (@matrixBlock)
set_option linter.checkUnivs false in
def columnBlockType := type_of% (@columnBlock)
set_option linter.checkUnivs false in
def rowBlockType := type_of% (@rowBlock)

end
end Specs.GeoEleven.D03.MatrixBlockAction
