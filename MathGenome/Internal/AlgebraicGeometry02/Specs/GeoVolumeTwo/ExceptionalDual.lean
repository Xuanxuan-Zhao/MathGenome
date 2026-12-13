import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TwistTrace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CanonicalCM
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalBlowup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction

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
namespace GeoVolumeTwo.ExceptionalDual
variable {X Y : Scheme.{u}}

/-- The closed right adjoint computes Hom from the quotient structure sheaf,
retaining the quotient module structure. -/
def ExtIn (i : X ⟶ Y) (V : Y.Modules) (c : ℕ) (W : X.Modules) : Prop :=
  ∃ D : ClosedAdjunction i, letI := D.additiveRight
    Nonempty ((D.right.rightDerived c).obj V ≅ W) ∧
    ∀ q : ℕ, q ≠ c → IsZero ((D.right.rightDerived q).obj V)

def CanonicalIn (i : X ⟶ Y) (V : Y.Modules) (c : ℕ) (W : X.Modules) : Prop :=
  IsClosedImmersion i ∧ IsCoherent W ∧ ExtIn i V c W ∧
  ∀ x : X, IsRegularLocalRing (StalkRing (i x)) ∧
    ringKrullDim (StalkRing (i x)) = ringKrullDim (StalkRing x) + c ∧
    ∃ _ : IsNoetherianRing (StalkRing x), ∃ _ : Module.Finite (StalkRing x) (ModuleStalk W x),
      AdvCommAlg.Gorenstein.Specs.IsCanonicalModuleValue (StalkRing x) (ModuleStalk W x)

/-- The map is evaluation, with its order reversed in the tensor product. -/
def LineBiduality (W : X.Modules) : Prop :=
  ∀ L : X.Modules, IsLineBundle L →
    ∃ e : L ≅ internalHom (internalHom L W) W,
    ∀ (U : X.Opens) (s : Γ(L,U)) (a : HomOn L W U),
      ∃ b : HomOn (internalHom L W) W U,
        (homToSheaf _ _).app (.op U) b = e.hom.app U s ∧
        AdditiveHomOn.apply b.val (Over.mk (𝟙 U)) ((homToSheaf L W).app (.op U) a) =
          AdditiveHomOn.apply a.val (Over.mk (𝟙 U)) s

def CurveDuality {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) (W : X.Modules) : Prop :=
  let H := baseCohomology p ⊤ 1
  (∃ tr : H.obj W →ₗ[k] k, ∀ F : X.Modules, IsCoherent F →
    Function.Bijective (fun f : F ⟶ W => tr.comp (H.map f).hom)) ∧
  LineBiduality W ∧
  (∀ L : X.Modules, IsLineBundle L →
    Nonempty (internalHom (SchemeFoundations.LineBundleSpecs.tensor W L) W ≅
      SchemeFoundations.LineBundleSpecs.dual L)) ∧
  Function.Bijective (fun a : k => multiply (Over.mk p) a W)

variable (A : CommRingCat.{u}) [IsLocalRing A]
abbrev B := blowup (Spec A) (center A)
abbrev point := Spec.map (CommRingCat.ofHom (residue A))
abbrev E := (baseChange (point A)).obj (B A)
abbrev inc := projection (B A) (point A)
abbrev L := (modulePullback (inc A)).obj (idealModule (imageIdeal (center A) (B A).hom))

/-- The adjoint of the sections identification agrees with it away from the fibre. -/
def Comparison (V : (Spec A).Modules) (W : (B A).left.Modules) : Prop :=
  ∃ e : V ≅ (Scheme.Modules.pushforward (B A).hom).obj W,
    let f := ((Scheme.Modules.pullbackPushforwardAdjunction (B A).hom).homEquiv V W).symm e.hom
    ∀ U : (B A).left.Opens, Disjoint (U : Set _) (Set.range (inc A)) →
      IsIso (f.app U)

end GeoVolumeTwo.ExceptionalDual
open GeoVolumeTwo.ExceptionalDual
namespace Specs.GeoVolumeTwo.ExceptionalDual

def result : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → SurfacePresentation (Spec A) →
    NormalModificationVanishing (Spec A) →
    ∃ (S : CommRingCat.{u}) (_ : IsRegularLocalRing S) (_ : Algebra S A),
      Function.Surjective (algebraMap S A) ∧
      ∃ (d N : ℕ) (M : ProjectiveComparison S N)
        (i : (B A).left ⟶ P M.p) (W : (B A).left.Modules) (D : (E A).left.Modules),
        ringKrullDim S = (d : WithBot ℕ∞) ∧ 2 ≤ d ∧
        i ≫ structuralMap M = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)) ∧
        CanonicalIn i (CanonicalTwist M) (N+d-2) W ∧
        CanonicalIn (inc A ≫ i) (CanonicalTwist M) (N+d-2+1) D ∧
        Comparison A ((associatedSheaf A).obj
          (AdvCommAlg.Gorenstein.CanonicalQuotient.omega S A d 2)) W ∧
        IsClosedImmersion (inc A) ∧ ExtIn (inc A) W 1 D ∧ IsLineBundle (L A) ∧
        Nonempty (D ≅ SchemeFoundations.LineBundleSpecs.tensor
          ((modulePullback (inc A)).obj W) (SchemeFoundations.LineBundleSpecs.dual (L A))) ∧
        CurveDuality (E A).hom D

end Specs.GeoVolumeTwo.ExceptionalDual
