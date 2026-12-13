import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhAffine
import Mathlib.RingTheory.FiniteLength

noncomputable section
namespace GeoVolumeTwo.RH
attribute [local instance] scalars

def RestrictsVia (M : ModD) (C : TorusConnection) (f : M →+ C.V) : Prop :=
    (∀ (a : ℂ) m, f (algebraMap ℂ LineD a • m) = algebraMap ℂ K a • f m) ∧
    (∀ m, f (z • m) = Z • f m) ∧
    (∀ m, f (partialZ • m) = C.nabla (f m)) ∧
    (∀ m, f m ∈ C.sections) ∧
    (∀ m, f m = 0 ↔ ∃ n : ℕ, z ^ n • m = 0) ∧
    ∀ v ∈ C.sections, ∃ n : ℕ, Z ^ n • v ∈ Set.range f

def SimpleConnection (C : TorusConnection) : Prop :=
  Nontrivial C.V ∧ ∀ U : Submodule K C.V, (∀ v ∈ U, C.nabla v ∈ U) → U = ⊥ ∨ U = ⊤
end GeoVolumeTwo.RH

namespace Specs.GeoVolumeTwo.RhLength
open _root_.GeoVolumeTwo.RH _root_.GeoVolumeTwo.Differential
attribute [local instance] scalars

def length : Prop :=
  ∀ (M : ModD) (C : TorusConnection), Module.Finite LineD M → Restriction M C →
    FiniteDimensional ℂ (M →ₗ[LineD] Delta 1) ∧ IsFiniteLength LineD M

def factors : Prop :=
  ∀ (M : ModD) (C : TorusConnection), Restriction M C →
    ∀ S, SimpleFactor M S →
      (∃ B, Restriction S B) ∧
      ∀ B : TorusConnection, Restriction S B → Nontrivial B.V →
        MinimalExtension S B ∧ SimpleConnection B

def uniqueness : Prop :=
  ∀ (M N : ModD) (C : TorusConnection), MinimalExtension M C → MinimalExtension N C →
    ∀ (f : M →+ C.V) (g : N →+ C.V), RestrictsVia M C f → RestrictsVia N C g →
      ∃! e : M ≃ₗ[LineD] N, ∀ m, g (e m) = f m
end Specs.GeoVolumeTwo.RhLength
