import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCharts
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! The conormal rank and symmetric algebra model for the smooth-center part of SUR04. -/

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.BlowupOfIdeal (ReesModel)
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (IsLocallyFreeOfRank)
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra SectionMap)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (SmoothCenter Z i)

namespace Specs.SchemeFoundations.ExceptionalConormalSymmetricModel

universe u

/-- The linear map on sections induced by a morphism of module sheaves. -/
noncomputable def sectionLinearMap {Y : Scheme.{u}} {M N : Y.Modules} (f : M ⟶ N) (U : Y.Opens) :
    Γ(M, U) →ₗ[Γ(Y, U)] Γ(N, U) where
  toFun := f.app U
  map_add' x y := (f.app U).hom.map_add x y
  map_smul' r x := f.app_smul r x

/-- On every affine of the center the conormal, embedded through the degree-one
comparison, presents the base-changed Rees ring as its symmetric algebra. -/
def IsSymmetricModel {X : Scheme.{u}} (I : X.IdealSheafData) (A : QCGradedAlgebra (Z I))
    (b : conormal (i I) ≅ A.degree 1) : Prop :=
  ∀ U : (Z I).affineOpens, IsSymmetricAlgebra
    ((A.grading U.1 1).subtype.comp ((A.degreeSections U.1 1).toLinearMap.comp
      (sectionLinearMap b.hom U.1)))

def ConormalRankStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {d c : ℕ},
    SmoothCenter s I d c →
    ∀ {M : ReesModel I} {A : QCGradedAlgebra (Z I)} (a : SectionMap (i I) M.algebra A),
      a.IsAffineTensor → (conormal (i I) ≅ A.degree 1) →
      IsLocallyFreeOfRank (conormal (i I)) c

def SymmetricModelStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {d c : ℕ}
    {M : ReesModel I} {A : QCGradedAlgebra (Z I)},
    SmoothCenter s I d c →
    ∀ (a : SectionMap (i I) M.algebra A), a.IsAffineTensor →
      ∀ (b : conormal (i I) ≅ A.degree 1), IsSymmetricModel I A b

end Specs.SchemeFoundations.ExceptionalConormalSymmetricModel
