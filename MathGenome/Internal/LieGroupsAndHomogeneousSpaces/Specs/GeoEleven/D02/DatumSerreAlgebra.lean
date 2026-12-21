import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumSimpleBases
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.SerreSimplicity

/-! The complex Serre algebra in the realization of an integral datum (D02.08).
The matrix and all predicted weights use the specified integral coroot pairings. -/

namespace GeoEleven.D02.DatumSerreAlgebraSpecs

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open LieAlgebrasAndRepresentations.Serre

universe u

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
variable (D : IntegralRootDatum Λ) (x : {x // isRegularValue D x})

/-- Cartan rows index simple coroots and columns index simple roots. -/
def cartanMatrixValue : Matrix (Simple D x) (Simple D x) ℤ :=
  fun i j => j.val (D.pairing (simpleRoot D i)).val

/-- A root's prescribed joint eigenvalues on the actual Cartan generators. -/
def rootWeightValue (β : D.roots) : Simple D x → ℂ :=
  fun i => (β.val (D.pairing (simpleRoot D i)).val : ℂ)

def cartanMatrixType : Type (u + 1) :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}), Matrix (Simple D x) (Simple D x) ℤ

def rootWeightType : Type (u + 1) :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}), D.roots → Simple D x → ℂ

def cartanConditionsType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}), CartanConditions (cartanMatrixValue D x)

def finiteType : Prop := by
  classical
  exact ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}),
    let A := cartanMatrixValue D x
    Module.Finite ℂ (Algebra A) ∧
    (⨆ χ : Simple D x → ℂ, weightSpace A χ) = ⊤ ∧
    (∀ χ : Simple D x → ℂ, χ ≠ 0 →
      (weightSpace A χ ≠ ⊥ ↔ ∃ β : D.roots, χ = rootWeightValue D x β)) ∧
    (∀ β : D.roots, Module.finrank ℂ (weightSpace A (rootWeightValue D x β)) = 1) ∧
    weightSpace A 0 = cartan A ∧
    Module.finrank ℂ (cartan A) = Nat.card (Simple D x) ∧
    Module.finrank ℂ (Algebra A) = Nat.card (Simple D x) + Nat.card D.roots

def semisimpleType : Prop := by
  classical
  exact ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}),
    LieAlgebra.radical ℂ (Algebra (cartanMatrixValue D x)) = ⊥

end GeoEleven.D02.DatumSerreAlgebraSpecs
