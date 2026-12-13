import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FormalFunctions

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.FormalFunctions
open Specs.SchemeFoundations.CohomologyAdicFiltration
open SchemeFoundations.DerivedSchemeSections (sections)
open Specs.SchemeFoundations
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.FormalFunctions
open _root_.GeoVolumeTwo

/-- Volume I COH08, in the quotient sheaf presentation, including evaluation
on every representative at every level. -/
def formalFunctions : Prop := formalFunctionsType.{u}

/-- Global functions on the actual fibre products, with component maps. -/
def formalFunctionsRing : Prop := formalFunctionsRingType.{u}

attribute [local instance] HasDerivedCategory.standard

/-- The quotient is the direct image of the restriction. The unit formula
identifies its reduction map, hence also the transitions (by epimorphy).
The affine Leray edge compares the cohomology with that on the thickening. -/
def thickeningComparison : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
    (I : Ideal A) (F : X.Modules), IsCoherent F → ∀ m : ℕ,
    let i := thickeningι f I m
    let G := (Scheme.Modules.pullback i).obj F
    (∃ e : quotient f I F m ≅ (Scheme.Modules.pushforward i).obj G,
      quotientπ f I F m ≫ e.hom = (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F) ∧
    ∃ L : AdvancedHomologicalAlgebra.GrothendieckSpectralSequence.Package
        (Scheme.Modules.pushforward i) (sections ⊤),
      ∀ q : ℕ, IsIso ((AcyclicPushforwardCohomology.rowEdgeValue i ⊤ L q).app G)

/-- Includes completion at the maximal ideal of a local ring. -/
def localVanishing : Prop :=
  ∀ {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A), I ≠ ⊤ →
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
      Subsingleton (AdicCompletion I M) → Subsingleton M

end Specs.GeoVolumeTwo.FormalFunctions
