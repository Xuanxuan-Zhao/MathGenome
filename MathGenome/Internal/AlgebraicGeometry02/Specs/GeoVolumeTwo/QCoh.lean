import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

open AlgebraicGeometry CategoryTheory
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.QCoh
open _root_.GeoVolumeTwo Specs.SchemeFoundations
set_option backward.isDefEq.respectTransparency false

def coordinates : Prop :=
  AssociatedAffineSheaves.module_coordinates.{u} ∧
  AssociatedAffineSheaves.module_morphisms.{u} ∧
  QuasiCoherentAffineTest.module_affine_test.{u}

def comparisons : Prop :=
  AssociatedAffineSheaves.module_restriction.{u} ∧
  QuasiCoherentAffineTest.module_tensor_restriction.{u} ∧
  QuasiCoherentAffineTest.module_restriction_compatibility.{u} ∧
  AssociatedAffineSheaves.module_pullback.{u}

def finiteFree : Prop :=
  ∀ (A : CommRingCat.{u}) (M : ModuleCat.{u} A),
    IsFiniteLocallyFree (tilde M) ↔ Module.Finite A M ∧ Module.Projective A M

def rank : Prop :=
  ∀ (A : CommRingCat.{u}) (M : ModuleCat.{u} A) (d : ℕ),
    IsLocallyFreeOfRank (tilde M) d ↔ Module.Finite A M ∧ Module.Projective A M ∧
      ∀ p : PrimeSpectrum A, Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) = d

def flat : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens} {V : X.Opens}
    (_ : IsAffineOpen U) (hV : IsAffineOpen V) (hle : V ≤ f ⁻¹ᵁ U)
    (F : X.Modules) (M : ModuleCat.{u} Γ(X, V)) (_ : tilde M ≅ F.restrict hV.fromSpec),
    letI := (f.appLE U V hle).hom.toAlgebra
    letI := Module.restrictScalars Γ(S, U) Γ(X, V) M
    (∀ x ∈ V, RelativeFlatLocus.flatAt f F x) ↔ Module.Flat Γ(S, U) M

def reconstruction : Prop :=
  ∀ (A : CommRingCat.{u}) (F : (Spec A).Modules),
    IsQuasicoherent F ↔ IsIso F.fromTildeΓ

def relativeFlatness : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules), IsQuasicoherent F →
    (IsRelativelyFlat f F ↔
      ∀ {U : S.Opens} {V : X.Opens} (_ : IsAffineOpen U) (hV : IsAffineOpen V)
        (hle : V ≤ f ⁻¹ᵁ U),
        let M := (moduleSpecΓFunctor (R := Γ(X, V))).obj (F.restrict hV.fromSpec)
        letI := (f.appLE U V hle).hom.toAlgebra
        letI := Module.restrictScalars Γ(S, U) Γ(X, V) M
        Module.Flat Γ(S, U) M)

end Specs.GeoVolumeTwo.QCoh
