import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalSuccessors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ExceptionalDual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GeoVolumeTwo GeoVolumeTwo.RationalSections
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (P)
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality (CanonicalTwist structuralMap)
open Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction (ClosedAdjunction)
open SchemeFoundations.LineBundleSpecs (ModuleStalk StalkRing IsLineBundle internalHom HomOn
  tensorSection homToSheaf AdditiveHomOn)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange (multiply)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GeoVolumeTwo.ExceptionalDual
namespace Specs.GeoVolumeTwo.SURA11

def result : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → ¬ IsRegularLocalRing A → SurfacePresentation (Spec A) →
    NormalModificationVanishing (Spec A) →
    IsNormalModification (B A).hom ∧
    (∀ z : (B A).left, (B A).hom z = closedPoint A → IsClosed ({z} : Set (B A).left) →
      NormalModificationVanishing (Spec ((B A).left.presheaf.stalk z))) ∧
    Sections (B A).hom ∧
    (∃ h, _root_.GeoVolumeTwo.RationalBlowup.Graded (imageIdeal (center A) (B A).hom) h (B A).hom) ∧
    ∃ (S : CommRingCat.{u}) (_ : IsRegularLocalRing S) (_ : Algebra S A),
      Function.Surjective (algebraMap S A) ∧
      ∃ (d N : ℕ) (M : ProjectiveComparison S N)
        (i : (B A).left ⟶ P M.p) (W : (B A).left.Modules) (D : (E A).left.Modules),
        ringKrullDim S = (d : WithBot ℕ∞) ∧ 2 ≤ d ∧
        i ≫ structuralMap M = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)) ∧
        CanonicalIn i (CanonicalTwist M) (N+d-2) W ∧
        CanonicalIn (inc A ≫ i) (CanonicalTwist M) (N+d-2+1) D ∧
        (let V := (associatedSheaf A).obj
          (AdvCommAlg.Gorenstein.CanonicalQuotient.omega S A d 2)
         ∃ e : V ≅ (Scheme.Modules.pushforward (B A).hom).obj W,
           Epi (((Scheme.Modules.pullbackPushforwardAdjunction (B A).hom).homEquiv V W).symm e.hom)) ∧
        IsClosedImmersion (inc A) ∧ ExtIn (inc A) W 1 D ∧ IsLineBundle (L A) ∧
        Nonempty (D ≅ SchemeFoundations.LineBundleSpecs.tensor
          ((modulePullback (inc A)).obj W) (SchemeFoundations.LineBundleSpecs.dual (L A)))

end Specs.GeoVolumeTwo.SURA11
