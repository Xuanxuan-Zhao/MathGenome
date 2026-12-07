import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalAmbientCharts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentDifferentials

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Specs.SchemeFoundations.ConormalAmbientCharts
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open scoped AlgebraicGeometry

namespace Specs.SchemeFoundations.ConormalAffineSections

universe u

noncomputable section

variable {Z P S : Scheme.{u}}

/-- Sections on an open, with their action by its own ring of functions. -/
abbrev sectionModule {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) : ModuleCat Γ(X, U) :=
  PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)

/-- The identification of the quotient of the ambient ring with the ring of the closed chart. -/
def quotientRingIso (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens) :
    Γ(P, U.1) ⧸ RingHom.ker (i.app U.1).hom ≃+* Γ(Z, i ⁻¹ᵁ U.1) :=
  RingHom.quotientKerEquivOfSurjective (i.app_surjective U.1 U.2)

/-- The conormal module of the chart, with its quotient action transported to
the actual section ring of the inverse image. -/
def conormalModule (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens) :
    ModuleCat Γ(Z, i ⁻¹ᵁ U.1) :=
  (ModuleCat.restrictScalars (quotientRingIso i U).symm.toRingHom).obj
    (ModuleCat.of _ (RingHom.ker (i.app U.1).hom).Cotangent)

abbrev closedChart (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens) : Z.affineOpens :=
  ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩

/-- Identify the global sections on the restricted sheaf with the sections on
the original open. -/
def chartSections {X : Scheme.{u}} (U : X.affineOpens) (M : X.Modules) :
    Γ(M.restrict U.2.fromSpec, ⊤) ≅ Γ(M, U.1) :=
  M.restrictAppIso U.2.fromSpec ⊤ ≪≫ M.presheaf.mapIso (eqToIso (chartImageTop U).symm).op

def ConormalAffineChartIsoType :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens),
    tilde (conormalModule i U) ≅ (conormal i).restrict (closedChart i U).2.fromSpec

def ConormalAffineChartFormula (e : ConormalAffineChartIsoType.{u}) : Prop :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens)
      (r : RingHom.ker (i.app U.1).hom),
    (chartSections (closedChart i U) (conormal i)).hom
      ((e i U).hom.app ⊤ (tilde.toOpen (conormalModule i U) ⊤
        ((RingHom.ker (i.app U.1).hom).toCotangent r))) = conormalSection i U.1 r

def conormal_affine_chart : Prop :=
  ∃ e : ConormalAffineChartIsoType.{u}, ConormalAffineChartFormula e

def ConormalAffineSectionsType :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens),
    sectionModule (conormal i) (i ⁻¹ᵁ U.1) ≅ conormalModule i U

def ConormalAffineSectionsFormula (e : ConormalAffineSectionsType.{u}) : Prop :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens)
      (r : RingHom.ker (i.app U.1).hom),
    (e i U).hom (conormalSection i U.1 r) = (RingHom.ker (i.app U.1).hom).toCotangent r

def conormal_affine_sections : Prop :=
  ∃ e : ConormalAffineSectionsType.{u}, ConormalAffineSectionsFormula e

/-- The action of ambient sections through the quotient agrees with the
original ambient action on the cotangent module. -/
def conormal_scalar_compatibility : Prop :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens)
      (a : Γ(P, U.1)) (m : (RingHom.ker (i.app U.1).hom).Cotangent),
    letI : Module Γ(Z, i ⁻¹ᵁ U.1) (RingHom.ker (i.app U.1).hom).Cotangent :=
      (conormalModule i U).isModule
    i.app U.1 a • m = a • m

abbrev differentialModule (p : P ⟶ S) (U : P.Opens) (V : S.Opens) (h : U ≤ p ⁻¹ᵁ V) :=
  CommRingCat.KaehlerDifferential (p.appLE V U h)

/-- Extension of scalars uses the section map of the closed immersion. -/
abbrev chartTensor (i : Z ⟶ P) (U : P.Opens) (N : ModuleCat Γ(P, U)) :=
  (ModuleCat.extendScalars (i.app U).hom).obj N

def PullbackDifferentialsAffineSectionsType :=
  ∀ {Z P S : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (p : P ⟶ S)
      (U : P.affineOpens) (V : S.affineOpens) (h : U.1 ≤ p ⁻¹ᵁ V.1),
    sectionModule ((Scheme.Modules.pullback i).obj (relativeDifferentials p)) (i ⁻¹ᵁ U.1) ≅
      chartTensor i U.1 (differentialModule p U.1 V.1 h)

def PullbackDifferentialsAffineSectionsFormula (e : PullbackDifferentialsAffineSectionsType.{u}) :
    Prop :=
  ∀ {Z P S : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (p : P ⟶ S)
      (U : P.affineOpens) (V : S.affineOpens) (h : U.1 ≤ p ⁻¹ᵁ V.1) (b : Γ(P, U.1)),
    (e i p U V h).hom (pullSection i (relativeDifferentials p) U.1
      ((relativeDifferential p).d b)) =
      ModuleCat.ExtendRestrictScalarsAdj.Unit.map (i.app U.1).hom
        (X := differentialModule p U.1 V.1 h) (CommRingCat.KaehlerDifferential.d b)

def pullback_differentials_affine_sections : Prop :=
  ∃ e : PullbackDifferentialsAffineSectionsType.{u}, PullbackDifferentialsAffineSectionsFormula e

end

end Specs.SchemeFoundations.ConormalAffineSections
