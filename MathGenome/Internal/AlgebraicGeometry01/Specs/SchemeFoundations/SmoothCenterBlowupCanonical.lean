import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCharts

/-! The canonical bundle and the determinant of the blowup projection in SUR04. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open SchemeFoundations.LineBundleSpecs (IsLineBundle tensor tensorPower dual)

namespace Specs.SchemeFoundations.SmoothCenterBlowupCanonical

universe u

variable {X : Scheme.{u}}

/-- A morphism of module sheaves, evaluated as a linear map on sections. -/
def onSections {T : Scheme.{u}} {M N : T.Modules} (f : M ⟶ N) (U : T.Opens) :
    Γ(M, U) →ₗ[Γ(T, U)] Γ(N, U) where
  toFun := f.app U
  map_add' a b := (f.app U).hom.map_add a b
  map_smul' r a := f.app_smul r a

/-- The map on top forms is characterized on wedges of differentials of
local functions, including after pullback from any ambient open. -/
def IsDeterminantPullback {S Y : Scheme.{u}} (s : X ⟶ S) (f : Y ⟶ X) (d : ℕ)
    (δ : (Scheme.Modules.pullback f).obj (relativeDifferentialForms s d) ⟶
      relativeDifferentialForms (f ≫ s) d) : Prop :=
  ∀ (U : X.Opens) (x : Fin d → Γ(X, U)),
    δ.app (f ⁻¹ᵁ U)
        (pullSection f (relativeDifferentialForms s d) U
          (exteriorProduct (relativeDifferentials s) d U (fun a ↦ (relativeDifferential s).d (x a)))) =
      exteriorProduct (relativeDifferentials (f ≫ s)) d (f ⁻¹ᵁ U)
        (fun a ↦ (relativeDifferential (f ≫ s)).d (f.app U (x a)))

/-- The canonical line isomorphism for the blowup and the compatible
vanishing of the pullback of top forms along the full exceptional divisor. -/
def CanonicalBundleStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (d c : ℕ),
    SmoothCenter s I d c →
    let ω := relativeDifferentialForms (π I ≫ s) d
    let W := (Scheme.Modules.pullback (π I)).obj (relativeDifferentialForms s d)
    let J := idealModule (exceptionalIdeal I)
    IsLineBundle ω ∧ IsLineBundle W ∧ IsLineBundle J ∧
    Nonempty (ω ≅ tensor W (tensorPower (dual J) (c - 1))) ∧
    ∃ δ : W ⟶ ω, Mono δ ∧ IsDeterminantPullback s (π I) d δ ∧
      ∀ U : (B I).affineOpens,
        LinearMap.range (onSections δ U.1) =
          ((exceptionalIdeal I).ideal U ^ (c - 1)) •
            (⊤ : Submodule Γ(B I, U.1) Γ(ω, U.1))

end Specs.SchemeFoundations.SmoothCenterBlowupCanonical
