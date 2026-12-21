import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.Complexification
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.TensorProduct.Prod
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RealFormsConjugations
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.SemisimpleBaseChange

/-! Scalar extension and descent for the tensor product complexification. -/

set_option linter.checkUnivs false

open scoped TensorProduct
open LieAlgebrasAndRepresentations.RealForms
open Specs.LieAlgebrasAndRepresentations.TraceCriterion (killingForm_value)

universe u v w

namespace Specs.GeoEleven.C05.ComplexLieBaseChange

open Complexification (space ofReal conjugation)

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]
variable {M : Type v} [LieRing M] [LieAlgebra ℝ M]
variable {N : Type w} [LieRing N] [LieAlgebra ℝ N]

/-- Scalar extension of a real Lie map. -/
def map (f : L →ₗ⁅ℝ⁆ M) : space L →ₗ⁅ℂ⁆ space M :=
  { f.toLinearMap.baseChange ℂ with
    map_lie' := fun {x y} =>
      (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) f).map_lie x y }

def map_type := ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
  {M : Type v} [LieRing M] [LieAlgebra ℝ M], (L →ₗ⁅ℝ⁆ M) → (space L →ₗ⁅ℂ⁆ space M)

def map_tmul_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {M : Type v} [LieRing M] [LieAlgebra ℝ M]
    (f : L →ₗ⁅ℝ⁆ M) (z : ℂ) (x : L), map f (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] f x

def map_id_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L],
    map (LieHom.id : L →ₗ⁅ℝ⁆ L) = LieHom.id

def map_comp_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {M : Type v} [LieRing M] [LieAlgebra ℝ M]
    {N : Type w} [LieRing N] [LieAlgebra ℝ N]
    (g : M →ₗ⁅ℝ⁆ N) (f : L →ₗ⁅ℝ⁆ M), map (g.comp f) = (map g).comp (map f)

def map_ofReal_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {M : Type v} [LieRing M] [LieAlgebra ℝ M]
    (f : L →ₗ⁅ℝ⁆ M) (x : L), map f (ofReal L x) = ofReal M (f x)

def map_conjugation_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {M : Type v} [LieRing M] [LieAlgebra ℝ M]
    (f : L →ₗ⁅ℝ⁆ M) (x : space L),
    map f (conjugation L x) = conjugation M (map f x)

/-- Scalar extension of a real Lie equivalence. -/
def mapEquiv (e : L ≃ₗ⁅ℝ⁆ M) : space L ≃ₗ⁅ℂ⁆ space M :=
  { e.toLinearEquiv.baseChange ℝ ℂ L M with
    map_lie' := fun {x y} => (map (e : L →ₗ⁅ℝ⁆ M)).map_lie x y }

def mapEquiv_type := ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
  {M : Type v} [LieRing M] [LieAlgebra ℝ M], (L ≃ₗ⁅ℝ⁆ M) → (space L ≃ₗ⁅ℂ⁆ space M)

def mapEquiv_tmul_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {M : Type v} [LieRing M] [LieAlgebra ℝ M]
    (e : L ≃ₗ⁅ℝ⁆ M) (z : ℂ) (x : L), mapEquiv e (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] e x

/-- Coefficient conjugation, packaged with its involution and semilinearity laws. -/
def realStructure (L : Type u) [LieRing L] [LieAlgebra ℝ L] :
    Conjugation (space L) :=
  coefficientConjugation L

def realStructure_type :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], Conjugation (space L)

def realStructure_map_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L],
    (realStructure L).map = conjugation L

def fixedEquiv_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L],
    ∃ e : L ≃ₗ⁅ℝ⁆ (realStructure L).fixed,
    ∀ x, (e x : space L) = ofReal L x

def conjugation_fixed_iff_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (x : space L), conjugation L x = x ↔ ∃ y : L, ofReal L y = x

def fixedComplexification_type : Prop :=
  ∀ {H : Type u} [LieRing H] [LieAlgebra ℂ H] (σ : Conjugation H),
    ∃ e : space σ.fixed ≃ₗ⁅ℂ⁆ H,
      ∀ (z : ℂ) (x : σ.fixed), e (z ⊗ₜ[ℝ] x) = z • (x : H)

section ComplexTarget

variable {H : Type v} [LieRing H] [LieAlgebra ℂ H]

/-- Extension into an already complex target, by complex-linear evaluation. -/
noncomputable def lift (f : L →ₗ⁅ℝ⁆ H) : space L →ₗ⁅ℂ⁆ H :=
  let linear : space L →ₗ[ℂ] H := TensorProduct.AlgebraTensorModule.lift
      { toFun := fun z : ℂ => z • f.toLinearMap
        map_add' := fun a b => add_smul a b _
        map_smul' := by
          intro r z
          ext x
          exact mul_smul r z (f x) }
  { linear with
    map_lie' := by
      intro x y
      change linear ⁅x, y⁆ = ⁅linear x, linear y⁆
      induction x using TensorProduct.inductionOn with
      | tmul a x =>
        induction y using TensorProduct.inductionOn with
        | tmul b y =>
          change (a * b) • f ⁅x, y⁆ = ⁅a • f x, b • f y⁆
          rw [f.map_lie, smul_lie, lie_smul, mul_smul]
        | add y z hy hz => simp only [LieRing.lie_add, map_add, hy, hz]
      | add x z hx hz => simp only [LieRing.add_lie, map_add, hx, hz] }

def lift_type := ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
  {H : Type v} [LieRing H] [LieAlgebra ℂ H], (L →ₗ⁅ℝ⁆ H) → (space L →ₗ⁅ℂ⁆ H)

def lift_tmul_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {H : Type v} [LieRing H] [LieAlgebra ℂ H]
    (f : L →ₗ⁅ℝ⁆ H) (z : ℂ) (x : L), lift f (z ⊗ₜ[ℝ] x) = z • f x

def lift_unique_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {H : Type v} [LieRing H] [LieAlgebra ℂ H]
    (f : L →ₗ⁅ℝ⁆ H) (g : space L →ₗ⁅ℂ⁆ H),
    (∀ x, g (ofReal L x) = f x) → g = lift f

end ComplexTarget

/-- Complexification distributes over the Lie direct sum of two algebras. -/
def prodEquiv (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    (M : Type v) [LieRing M] [LieAlgebra ℝ M] :
    space (L × M) ≃ₗ⁅ℂ⁆ (space L × space M) :=
  { TensorProduct.prodRight ℝ ℂ ℂ L M with
    map_lie' := by
      intro x y
      let e := TensorProduct.prodRight ℝ ℂ ℂ L M
      change e ⁅x, y⁆ = ⁅e x, e y⁆
      induction x using TensorProduct.inductionOn with
      | tmul a x =>
        induction y using TensorProduct.inductionOn with
        | tmul b y => rfl
        | add y z hy hz => simp only [LieRing.lie_add, map_add, hy, hz]
      | add x z hx hz => simp only [LieRing.add_lie, map_add, hx, hz] }

def prodEquiv_type := ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L]
  (M : Type v) [LieRing M] [LieAlgebra ℝ M], space (L × M) ≃ₗ⁅ℂ⁆ (space L × space M)

def prodEquiv_tmul_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {M : Type v} [LieRing M] [LieAlgebra ℝ M]
    (z : ℂ) (x : L) (y : M), prodEquiv L M (z ⊗ₜ[ℝ] (x, y)) = (z ⊗ₜ[ℝ] x, z ⊗ₜ[ℝ] y)

def center_baseChange_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L],
    (LieAlgebra.center ℝ L).baseChange ℂ = LieAlgebra.center ℂ (space L)

def killingForm_baseChange_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    killingForm_value ℂ (space L) = (killingForm_value ℝ L).baseChange ℂ

def killingForm_nondegenerate_baseChange_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    (killingForm_value ℝ L).Nondegenerate → (killingForm_value ℂ (space L)).Nondegenerate

end Specs.GeoEleven.C05.ComplexLieBaseChange
