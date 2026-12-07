import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCharts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothDimensionStrata

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.RelativeProj (Gluing SectionMap IsComparison)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.SchemeFoundations.SmoothDimensionStrata

universe u

namespace Specs.SchemeFoundations.SmoothCenterBlowupStrata

noncomputable section

variable {X : Scheme.{u}}

/-- The ideal of the inverse-image center on the open subscheme. -/
abbrev openIdeal (I : X.IdealSheafData) (U : X.Opens) := imageIdeal I U.ι

abbrev blowupOpen (I : X.IdealSheafData) (U : X.Opens) := π I ⁻¹ᵁ U
abbrev centerOpen (I : X.IdealSheafData) (U : X.Opens) := i I ⁻¹ᵁ U
abbrev exceptionalOpen (I : X.IdealSheafData) (U : X.Opens) :=
  e I ⁻¹ᵁ blowupOpen I U

/-- Comparison with the restrictions of the actual blowup, center and full
exceptional divisor. The section map is the coefficientwise Rees map. -/
structure OpenRestriction (I : X.IdealSheafData) (U : X.Opens) where
  blowupIso : B (openIdeal I U) ≅ (blowupOpen I U).toScheme
  centerIso : Z (openIdeal I U) ≅ (centerOpen I U).toScheme
  exceptionalIso : E (openIdeal I U) ≅ (exceptionalOpen I U).toScheme
  blowup_over : blowupIso.hom ≫ (π I ∣_ U) = π (openIdeal I U)
  center_over : centerIso.hom ≫ (i I ∣_ U) = i (openIdeal I U)
  rees_comparison :
    ∃ (M : ReesModel I) (N : ReesModel (openIdeal I U))
      (a : SectionMap U.ι M.algebra N.algebra)
      (G : Gluing M.algebra (blowup X I))
      (H : Gluing N.algebra (blowup U.toScheme (openIdeal I U))),
      (∀ V b, N.polynomial (U.ι ⁻¹ᵁ V) (a.app V b) =
        (M.polynomial V b).map (U.ι.app V).hom) ∧ a.IsAffineTensor ∧
      IsComparison a G H (blowupIso.hom ≫ (blowupOpen I U).ι) ∧
      IsPullback (blowupIso.hom ≫ (blowupOpen I U).ι) (π (openIdeal I U)) (π I) U.ι
  exceptional_ideal :
    imageIdeal (exceptionalIdeal I) (blowupIso.hom ≫ (blowupOpen I U).ι) =
      exceptionalIdeal (openIdeal I U)
  exceptional_over_blowup :
    exceptionalIso.hom ≫ (e I ∣_ blowupOpen I U) =
      e (openIdeal I U) ≫ blowupIso.hom
  exceptional_over_center :
    exceptionalIso.hom ≫ (exceptionalOpen I U).ι ≫ p I =
      p (openIdeal I U) ≫ centerIso.hom ≫ (centerOpen I U).ι
  exceptional_pullback :
    IsPullback (e (openIdeal I U)) (p (openIdeal I U))
      (π (openIdeal I U)) (i (openIdeal I U))

def openRestrictionType : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens), Nonempty (OpenRestriction I U)

/-- Open restrictions with empty center, including strata of rank less than
the codimension. -/
def emptyCenterType : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens),
    IsEmpty (centerOpen I U) →
    U ≤ I.support.compl ∧ openIdeal I U = ⊤ ∧ exceptionalIdeal (openIdeal I U) = ⊤ ∧
      IsIso (π (openIdeal I U)) ∧ IsIso (π I ∣_ U) ∧
      IsEmpty (E (openIdeal I U)) ∧ IsEmpty (exceptionalOpen I U)

def stratumCenterType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)] (c d : ℕ),
    0 < c → ConstantCodimension (i I) c →
    let U := dimensionStratum s d
    (Nonempty (centerOpen I U) → SmoothCenter (U.ι ≫ s) (openIdeal I U) d c) ∧
      (d < c → IsEmpty (centerOpen I U))

def stratumCoversType : Prop :=
  ∀ {X S : Scheme.{u}} (s : X ⟶ S) [Smooth s] (I : X.IdealSheafData),
    (⨆ d : ℕ, blowupOpen I (dimensionStratum s d)) = ⊤ ∧
    (⨆ d : ℕ, centerOpen I (dimensionStratum s d)) = ⊤ ∧
    (⨆ d : ℕ, exceptionalOpen I (dimensionStratum s d)) = ⊤

def blowupProjectionType : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData),
    LocallyOfFiniteType (π I) ∧ QuasiCompact (π I) ∧ IsSeparated (π I)

def smoothStrataType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)] (c : ℕ),
    0 < c → ConstantCodimension (i I) c →
    Smooth (π I ≫ s) ∧ LocallyOfFiniteType (π I ≫ s) ∧
      QuasiCompact (π I ≫ s) ∧ IsSeparated (π I ≫ s) ∧
      (∀ d : ℕ, SmoothOfRelativeDimension d
        ((blowupOpen I (dimensionStratum s d)).ι ≫ π I ≫ s)) ∧
      ∀ x : B I, dimensionRank (π I ≫ s) x = dimensionRank s (π I x)

end

end Specs.SchemeFoundations.SmoothCenterBlowupStrata
