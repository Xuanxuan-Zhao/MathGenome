import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCanonical
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupStrata

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (sectionMap)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (B π i exceptionalIdeal)
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.SmoothDimensionStrata (dimensionStratum ConstantCodimension)

universe u

namespace Specs.SchemeFoundations.SmoothCenterBlowupCanonicalImage

noncomputable section

variable {X S : Scheme.{u}}

/-- The intrinsic top differential forms on a rank stratum, viewed on the ambient scheme. -/
def StratumForms (s : X ⟶ S) (d : ℕ) : X.Modules :=
  let j := (dimensionStratum s d).ι
  (Scheme.Modules.pushforward j).obj (relativeDifferentialForms (j ≫ s) d)

/-- The wedge of the differentials of a tuple of local functions. -/
def differentialWedge (s : X ⟶ S) (d : ℕ) (U : X.Opens) (x : Fin d → Γ(X, U)) :
    Γ(relativeDifferentialForms s d, U) :=
  exteriorProduct (relativeDifferentials s) d U (fun a ↦ (relativeDifferential s).d (x a))

/-- The intrinsic wedge, taken after restricting the functions to the stratum. -/
def stratumWedge (s : X ⟶ S) (d : ℕ) (U : X.Opens) (x : Fin d → Γ(X, U)) :
    Γ(StratumForms s d, U) :=
  let j := (dimensionStratum s d).ι
  differentialWedge (j ≫ s) d (j ⁻¹ᵁ U) (fun a ↦ j.app U (x a))

/-- The section comparisons and the frame rule supplied by the glued canonical forms. -/
def IsFrameComparison (s : X ⟶ S) (M : X.Modules)
    (p : ∀ d, M ⟶ StratumForms s d) : Prop :=
  ∀ (d : ℕ) (U : X.Opens) (_ : U ≤ dimensionStratum s d),
    Function.Bijective ((p d).app U) ∧
      ∀ (x : Fin d → Γ(X, U)) (m : Γ(M, U)),
        (p d).app U m = stratumWedge s d U x →
        IsIso (sectionMap (differentialWedge s d U x)) →
        IsIso (sectionMap m)

/-- Local frames for the determinant of the actual Rees projection, with its
coefficient given by a regular equation of the full inverse-image ideal. -/
def localDeterminantFramesType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)] (c : ℕ),
    0 < c → ConstantCodimension (i I) c →
    ∀ (M_X : X.Modules) (M_B : (B I).Modules)
      (p_X : ∀ d, M_X ⟶ StratumForms s d)
      (p_B : ∀ d, M_B ⟶ StratumForms (π I ≫ s) d)
      (q : (Scheme.Modules.pullback (π I)).obj M_X ⟶ M_B),
      IsFrameComparison s M_X p_X →
      IsFrameComparison (π I ≫ s) M_B p_B →
      (∀ (d : ℕ) (U : X.Opens) (_ : U ≤ dimensionStratum s d) (x : Fin d → Γ(X, U)),
        ∃ m : Γ(M_X, U), (p_X d).app U m = stratumWedge s d U x ∧
          (p_B d).app (π I ⁻¹ᵁ U) (q.app (π I ⁻¹ᵁ U) (pullSection (π I) M_X U m)) =
            stratumWedge (π I ≫ s) d (π I ⁻¹ᵁ U) (fun a ↦ (π I).app U (x a))) →
      ∀ y : B I, ∃ (V : (B I).affineOpens) (_ : y ∈ V.1)
        (a : Γ(B I, V.1)) (m' : Γ((Scheme.Modules.pullback (π I)).obj M_X, V.1))
        (n' : Γ(M_B, V.1)),
        a ∈ nonZeroDivisors Γ(B I, V.1) ∧
          (exceptionalIdeal I).ideal V = Ideal.span {a} ∧
          IsIso (sectionMap m') ∧ IsIso (sectionMap n') ∧
          q.app V.1 m' = a ^ (c - 1) • n'

end

end Specs.SchemeFoundations.SmoothCenterBlowupCanonicalImage
