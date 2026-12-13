import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupUniversalProperty
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReesProjectiveEmbedding
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReesImageIdealTwisting
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterExceptionalDivisor
import Mathlib.LinearAlgebra.TensorProduct.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct nonZeroDivisors
open Specs.SchemeFoundations
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.ProjAffineBaseChange (grading structureMap ringBaseMap)
open Specs.SchemeFoundations.RelativeProj (relativeProj)
open Specs.SchemeFoundations.ProjTwistingLine (twisting)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.Blowup

def charts : Prop :=
  BlowupModelStatement.{u} ∧ AffineReesStatement.{u} ∧ ChartStatement.{u} ∧
  ImageIdealSectionsStatement.{u} ∧
  ∀ {R : Type u} [CommRing R] (I : Ideal R) (a : I),
    let A := chartAlgebra I a.val
    I.map (algebraMap R A) = Ideal.span {algebraMap R A a.val} ∧
      algebraMap R A a.val ∈ A⁰

def exceptional : Prop :=
  BlowupUniversalProperty.ExceptionalCartierStatement.{u} ∧
  ReesImageIdealTwisting.ImageIdealTwistingStatement.{u} ∧
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData), ∃ M : ReesModel I,
    blowup X I = relativeProj X M.algebra ∧
    Nonempty (twisting X M.algebra ≅
      idealModule (imageIdeal I (relativeProj X M.algebra).hom))

def universal : Prop :=
  BlowupUniversalProperty.UniversalPropertyStatement.{u} ∧
  BlowupUniversalProperty.OffCenterStatement.{u} ∧
  BlowupUniversalProperty.BoundaryCasesStatement.{u}

def baseChange : Prop :=
  BlowupUniversalProperty.FlatBaseChangeStatement.{u} ∧
  ∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S], Flat (ringBaseMap (R := R) (S := S))

def projective : Prop :=
  ReesProjectiveEmbedding.ProjectiveOfLocalGenerators.{u} ∧
  ∀ (X : Scheme.{u}) [IsAffine X] (I : X.IdealSheafData) (n : ℕ)
    (s : Fin (n+1) → Γ(X, ⊤)),
    Ideal.span (Set.range s) = I.ideal ⟨⊤, isAffineOpen_top X⟩ →
    ∃ f : (blowup X I).left ⟶ (RelativeProjectiveSpace.projectiveSpace X n).left,
      IsClosedImmersion f ∧ f ≫ (RelativeProjectiveSpace.projectiveSpace X n).hom =
        (blowup X I).hom

/-- The fibre algebra is the Rees algebra tensored with R/I, with its inherited
multiplication. The maps below identify degree n with I^n/I^(n+1) by reduction
of monomials. This works for any centre, in particular a maximal ideal. -/
def fibre : Prop :=
  SmoothCenterExceptionalDivisor.ExceptionalRelativeProjStatement.{u} ∧
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData), ∃ M : ReesModel I,
    blowup X I = relativeProj X M.algebra ∧
    ∀ U : X.affineOpens,
      let R := Γ(X, U.1)
      let J := I.ideal U
      let K := R ⧸ J
      let G := grading K (M.algebra.grading U.1)
      (∃ j : Proj G ⟶ (blowup X I).left, IsPullback j (structureMap G)
        (blowup X I).hom (ringBaseMap (R := R) (S := K) ≫ U.2.fromSpec)) ∧
      ∀ n : ℕ,
        let P : Ideal R := J ^ n
        let Q := J • (⊤ : Submodule R P)
        (∀ x : P, x ∈ Q ↔ x.val ∈ J ^ (n+1)) ∧
        ∃ e : (P ⧸ Q) ≃ₗ[R] G n, ∀ x : P,
          (e (Submodule.Quotient.mk x) : K ⊗[R] M.algebra.ring U.1) =
            (1 : K) ⊗ₜ[R] (M.affineTerm U n x : M.algebra.ring U.1)

end Specs.GeoVolumeTwo.Blowup
