import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ComplexLieBaseChange
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs

/-! Simple modules for a complexified real Lie direct sum with a central factor. -/

namespace Specs.GeoEleven.D03.ReductiveModules
attribute [local instance 100] LieRing.ofAssociativeRing

open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.C05.ComplexLieBaseChange (mapEquiv prodEquiv)

set_option linter.checkUnivs false

universe uZ uS uG uV uW uL

variable {Z : Type uZ} [LieRing Z] [LieAlgebra ℝ Z]
variable {S : Type uS} [LieRing S] [LieAlgebra ℝ S]
variable {G : Type uG} [LieRing G] [LieAlgebra ℝ G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The complexification of the given real Lie direct sum. -/
def split (e : G ≃ₗ⁅ℝ⁆ (Z × S)) : space G ≃ₗ⁅ℂ⁆ (space Z × space S) :=
  (mapEquiv e).trans (prodEquiv Z S)

def split_type := ∀ {Z : Type uZ} [LieRing Z] [LieAlgebra ℝ Z]
    {S : Type uS} [LieRing S] [LieAlgebra ℝ S]
    {G : Type uG} [LieRing G] [LieAlgebra ℝ G],
  (G ≃ₗ⁅ℝ⁆ (Z × S)) → (space G ≃ₗ⁅ℂ⁆ (space Z × space S))

/-- Restriction along the inclusion of the second complexified summand. -/
def restrict (e : G ≃ₗ⁅ℝ⁆ (Z × S)) (ρ : space G →ₗ⁅ℂ⁆ Module.End ℂ V) :
    space S →ₗ⁅ℂ⁆ Module.End ℂ V :=
  ρ.comp ((split e).symm.toLieHom.comp (LieHom.inr ℂ (space Z) (space S)))

def restrict_type := ∀ {Z : Type uZ} [LieRing Z] [LieAlgebra ℝ Z]
    {S : Type uS} [LieRing S] [LieAlgebra ℝ S]
    {G : Type uG} [LieRing G] [LieAlgebra ℝ G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V],
  (G ≃ₗ⁅ℝ⁆ (Z × S)) → (space G →ₗ⁅ℂ⁆ Module.End ℂ V) →
    (space S →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Simplicity of the Lie module whose bracket is evaluation of the representation. -/
def IsSimple {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  letI := LieRingModule.compLieHom V ρ
  letI := LieModule.compLieHom V ρ
  LieModule.IsIrreducible ℂ L V

def IsSimple_type := ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {L : Type uL} [LieRing L] [LieAlgebra ℂ L],
  (L →ₗ⁅ℂ⁆ Module.End ℂ V) → Prop

/-- A linear functional giving the scalar action of the first complexified summand. -/
def HasCentralCharacter (e : G ≃ₗ⁅ℝ⁆ (Z × S)) (ρ : space G →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : space Z →ₗ[ℂ] ℂ) : Prop :=
  ∀ z v, ρ ((split e).symm (z, 0)) v = χ z • v

def HasCentralCharacter_type := ∀ {Z : Type uZ} [LieRing Z] [LieAlgebra ℝ Z]
    {S : Type uS} [LieRing S] [LieAlgebra ℝ S]
    {G : Type uG} [LieRing G] [LieAlgebra ℝ G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V],
  (G ≃ₗ⁅ℝ⁆ (Z × S)) → (space G →ₗ⁅ℂ⁆ Module.End ℂ V) → (space Z →ₗ[ℂ] ℂ) → Prop

/-- Isomorphism via an invertible complex-linear intertwiner. -/
def Isomorphic {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W) : Prop :=
  ∃ A : V ≃ₗ[ℂ] W, ∀ x v, A (ρ x v) = σ x (A v)

def Isomorphic_type := ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] {L : Type uL} [LieRing L] [LieAlgebra ℂ L],
  (L →ₗ⁅ℂ⁆ Module.End ℂ V) → (L →ₗ⁅ℂ⁆ Module.End ℂ W) → Prop

/-- The unique central functional and the simplicity of the restricted module. -/
def simple_restriction_type : Prop :=
  ∀ {Z : Type uZ} [LieRing Z] [LieAlgebra ℝ Z]
    {S : Type uS} [LieRing S] [LieAlgebra ℝ S]
    {G : Type uG} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [IsLieAbelian Z]
    (e : G ≃ₗ⁅ℝ⁆ (Z × S)) (ρ : space G →ₗ⁅ℂ⁆ Module.End ℂ V),
  IsSimple ρ → (∃! χ : space Z →ₗ[ℂ] ℂ, HasCentralCharacter e ρ χ) ∧
    IsSimple (restrict e ρ)

/-- The extension is simple, with the prescribed character and original restriction. -/
def simple_extension_type : Prop :=
  ∀ {Z : Type uZ} [LieRing Z] [LieAlgebra ℝ Z]
    {S : Type uS} [LieRing S] [LieAlgebra ℝ S]
    {G : Type uG} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [IsLieAbelian Z]
    (e : G ≃ₗ⁅ℝ⁆ (Z × S)) (σ : space S →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : space Z →ₗ[ℂ] ℂ),
  IsSimple σ → ∃! π : space G →ₗ⁅ℂ⁆ Module.End ℂ V,
    HasCentralCharacter e π χ ∧ restrict e π = σ ∧ IsSimple π

/-- Classification by the central character and the isomorphism class of the restriction. -/
def isomorphic_iff_type : Prop :=
  ∀ {Z : Type uZ} [LieRing Z] [LieAlgebra ℝ Z]
    {S : Type uS} [LieRing S] [LieAlgebra ℝ S]
    {G : Type uG} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [IsLieAbelian Z]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (e : G ≃ₗ⁅ℝ⁆ (Z × S)) (ρ : space G →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : space G →ₗ⁅ℂ⁆ Module.End ℂ W) (χ ψ : space Z →ₗ[ℂ] ℂ),
  IsSimple ρ → IsSimple σ → HasCentralCharacter e ρ χ → HasCentralCharacter e σ ψ →
    (Isomorphic ρ σ ↔ χ = ψ ∧ Isomorphic (restrict e ρ) (restrict e σ))

end Specs.GeoEleven.D03.ReductiveModules
