import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalDifferentialSequence
import Mathlib.AlgebraicGeometry.Modules.Tilde

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence

namespace Specs.SchemeFoundations.ConormalAmbientCharts

universe u

noncomputable section

/-- The inclusion of the second power of the defining ideal into its first power. -/
abbrev squareInclusion {Z P : Scheme.{u}} (i : Z ⟶ P) :
    (kernelPower i 2).toPresheafOfModules ⟶ (kernelPower i 1).toPresheafOfModules :=
  PresheafOfModules.Submodule.homOfLE (fun U ↦ by
    change RingHom.ker (i.app U.unop).hom ^ 2 ≤ RingHom.ker (i.app U.unop).hom ^ 1
    exact (Ideal.pow_le_self (I := RingHom.ker (i.app U.unop).hom)
      (n := 2) (by decide)).trans_eq (pow_one _).symm)

abbrev ambientCotangent {Z P : Scheme.{u}} (i : Z ⟶ P) : P.Modules :=
  (sheafifyModules P).obj (cotangentPresheaf i)

abbrev cotangentModule {Z P : Scheme.{u}} (i : Z ⟶ P) (U : P.Opens) :
    ModuleCat Γ(P, U) :=
  ModuleCat.of Γ(P, U) (RingHom.ker (i.app U).hom).Cotangent

/-- An ambient ideal section projected to the presheaf cokernel. -/
def quotientSection {Z P : Scheme.{u}} (i : Z ⟶ P) (U : P.Opens)
    (r : RingHom.ker (i.app U).hom) : (cotangentPresheaf i).obj (op U) :=
  (cokernel.π (squareInclusion i)).app (op U)
    ⟨r.1, by
      change r.1 ∈ RingHom.ker (i.app U).hom ^ 1
      simpa only [pow_one] using r.2⟩

abbrev cotangentUnit {Z P : Scheme.{u}} (i : Z ⟶ P) :
    cotangentPresheaf i ⟶ (ambientCotangent i).val :=
  PresheafOfModules.sheafificationHomEquiv (𝟙 P.ringCatSheaf.obj)
    (𝟙 (ambientCotangent i))

instance chartIsOpenImmersion {P : Scheme.{u}} (U : P.affineOpens) :
    IsOpenImmersion (IsAffineOpen.fromSpec (U := U.1) U.2) :=
  IsAffineOpen.isOpenImmersion_fromSpec U.2

theorem chartImageTop {P : Scheme.{u}} (U : P.affineOpens) :
    U.2.fromSpec ''ᵁ (⊤ : (Spec Γ(P, U.1)).Opens) = U.1 := by
  rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]

/-- The associated module on the affine ambient chart. -/
def CotangentChartIsoType :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens),
    tilde (cotangentModule i U.1) ≅ (ambientCotangent i).restrict U.2.fromSpec

/-- The comparison on global sections takes the class of an ideal section
to its image under the presheaf cokernel projection and sheafification unit. -/
def CotangentChartIsoQuotient (e : CotangentChartIsoType.{u}) : Prop :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens)
      (r : RingHom.ker (i.app U.1).hom),
    (ambientCotangent i).presheaf.map (eqToHom (chartImageTop U).symm).op
      (((ambientCotangent i).restrictAppIso U.2.fromSpec ⊤).hom
        ((e i U).hom.app ⊤ (tilde.toOpen (cotangentModule i U.1) ⊤
          ((RingHom.ker (i.app U.1).hom).toCotangent r)))) =
      (cotangentUnit i).app (op U.1) (quotientSection i U.1 r)

def cotangent_chart : Prop :=
  ∃ e : CotangentChartIsoType.{u}, CotangentChartIsoQuotient e

end

end Specs.SchemeFoundations.ConormalAmbientCharts
