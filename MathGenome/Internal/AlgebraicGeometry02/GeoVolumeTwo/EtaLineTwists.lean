import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLineTwists
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Serre
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.RepresentableProjectivePoints
open SchemeFoundations
open SchemeFoundations.LineBundleSpecs (IsLineBundle tensorPower nonvanishing)
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private finite_free_coherent coherent_of_locally_coherent coherent_of_iso coherent_isQuasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
universe u
noncomputable section
namespace GeoVolumeTwo.EtaLineTwists
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

theorem tensorLine {E L : X.Modules} (hE : IsFiniteLocallyFree E) (hL : IsLineBundle L) :
    IsFiniteLocallyFree (tensor E L) := by
  intro x
  obtain ⟨U, hx, n, ⟨e⟩⟩ := hE x
  obtain ⟨V, hy, ⟨d⟩⟩ := hL x
  let W := U ⊓ V
  let j := X.homOfLE (show W ≤ U from inf_le_left)
  let H := Scheme.Modules.restrictFunctor j
  let a := (Scheme.Modules.restrictFunctorCongr (show W.ι = j ≫ U.ι by simp [j]) ≪≫
    Scheme.Modules.restrictFunctorComp j U.ι).app E
  have : PreservesColimitsOfSize.{u,u} H := inferInstanceAs
    (PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor j))
  let b := LineBundles.restrictFrame (show W ≤ V from inf_le_right) d
  exact ⟨W, ⟨hx, hy⟩, n, ⟨LineBundles.tensorRestrictIso W.ι E L ≪≫
    LineBundles.tensorIso (Iso.refl _) b ≪≫ LineBundles.tensorUnitRight _ ≪≫
    a ≪≫ H.mapIso e ≪≫
    (SheafOfModules.mapFreeIso H (ULift.{u} (Fin n)) (Scheme.Modules.restrictUnitIso j).symm).symm⟩⟩

theorem bundleCoherent [IsLocallyNoetherian X] {E : X.Modules} (hE : IsFiniteLocallyFree E) :
    IsCoherent E := by
  apply coherent_of_locally_coherent E
  intro x
  obtain ⟨U, hx, n, ⟨e⟩⟩ := hE x
  let := isLocallyNoetherian_of_isOpenImmersion U.ι
  exact ⟨U, hx, coherent_of_iso e.symm (finite_free_coherent (X := U.toScheme) (ULift.{u} (Fin n)))⟩

theorem geometry : Specs.GeoVolumeTwo.EtaLineTwists.geometry.{u} := by
  intro K _ P C q _ hc
  let : IsProper P.hom := ProperProjectiveSpace.isProper _ 1
  let : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
  let : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  refine ⟨inferInstance, ⟨1, 𝟙 P.left, inferInstance, Category.id_comp _⟩, ?_, fun E hE =>
    ⟨bundleCoherent hE, fun n => tensorLine hE
      (LineBundles.powerIsLineBundle _ _ q.line.property (.ofNat n))⟩⟩
  apply SectionDenominators.ampleBasis P.left q.line
  intro x
  have hx : x ∈ (⨆ i, C.opens i) := C.cover.symm ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨e, _, _⟩ := C.affineCoordinates i
  have ha : IsAffineOpen (C.opens i) := IsAffine.of_isIso (C.affineIso i ≪≫ e).hom
  let t := LineBundles.tensorUnitLeft q.line.val
  refine ⟨_, ⟨ha, 1, Nat.one_pos, t.inv.app ⊤ (q.sectionAt i), ?_⟩, hi⟩
  obtain ⟨he, _⟩ := hc i
  rw [show (𝟙 P : P ⟶ P).left ⁻¹ᵁ C.opens i = C.opens i by simp] at he
  exact (nonvanishing_iso q.line.property
    (LineBundles.powerIsLineBundle _ _ q.line.property (.ofNat 1)) t.symm _).trans he

open Scheme.Modules (pullbackComp pullbackId pullbackPushforwardAdjunction)
open Specs.SchemeFoundations.AcyclicPushforwardCohomology (rowEdgeValue)
open Specs.SchemeFoundations.CoherentBaseChange (residueExtension)

private theorem isoVanishing {Y : Scheme.{u}} (f : Y ⟶ X) [IsIso f]
    {E : X.Modules} (hE : E.IsQuasicoherent) (hz : IsZero ((cohomology ⊤ 1).obj E)) :
    IsZero ((cohomology ⊤ 1).obj ((Scheme.Modules.pullback f).obj E)) := by
  let e := CategoryTheory.Equivalence.mk (Scheme.Modules.pullback f) (Scheme.Modules.pullback (inv f))
    (pullbackComp (inv f) f ≪≫ eqToIso (congrArg Scheme.Modules.pullback (IsIso.inv_hom_id f)) ≪≫
      pullbackId X).symm
    (pullbackComp f (inv f) ≪≫ eqToIso (congrArg Scheme.Modules.pullback (IsIso.hom_inv_id f)) ≪≫
      pullbackId Y)
  have : (Scheme.Modules.pullback f).IsEquivalence := e.isEquivalence_functor
  let a := asIso ((pullbackPushforwardAdjunction f).unit.app E)
  let G := (Scheme.Modules.pullback f).obj E
  obtain ⟨L, h⟩ := ZCoh.affineComparison f ⊤
  have := h G (RelativeProj.isQuasicoherent_pullback f E hE) 1
  let b := (cohomology ⊤ 1).mapIso a ≪≫ asIso ((rowEdgeValue f ⊤ L 1).app G)
  have sub := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso b.symm)
  exact ModuleCat.isZero_iff_subsingleton.mpr sub

theorem specialZero : Specs.GeoVolumeTwo.EtaLineTwists.specialZero.{u} := by
  intro K _ P E hE hz
  let I := IsLocalRing.maximalIdeal K
  let T := residueExtension P.hom ⟨I, inferInstance⟩
  let r := algebraMap K I.ResidueField
  have : IsIso (CommRingCat.ofHom r) :=
    (RingEquiv.ofBijective r ⟨r.injective, I.algebraMap_residueField_surjective⟩).toCommRingCatIso.isIso_hom
  have : IsIso T.projection := T.cartesian.isIso_fst_of_isIso
  have : IsProper P.hom := ProperProjectiveSpace.isProper _ 1
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have h := isoVanishing T.projection (coherent_isQuasicoherent (bundleCoherent hE)) hz
  have sub := ModuleCat.isZero_iff_subsingleton.mp h
  exact ModuleCat.isZero_iff_subsingleton.mpr sub

end GeoVolumeTwo.EtaLineTwists
