import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA10
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Leray
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.DerivedSchemeSections (sections inverseImageScalars)
open SchemeFoundations.LineBundles (unit pullbackUnitIso)
open Specs.SchemeFoundations.AcyclicPushforwardCohomology (columnEdgeValue)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (comparisonValueOnSquare)
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open AdvancedHomologicalAlgebra.GrothendieckEdges
open private unit_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators

universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace GeoVolumeTwo.RationalLocal

variable {X Y T S : Scheme.{u}}

lemma structureIso (f : Y ⟶ X) (h : ∀ U, IsIso (f.app U)) :
    IsIso (Leray.structureMap f) := by
  have eq : Leray.structureMap f = (show unit X ⟶ (Scheme.Modules.pushforward f).obj (unit Y)
      from SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
    (Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction f)
      (unit X) (unit Y) (pullbackUnitIso f).hom).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom)
  rw [eq]
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  have := h U
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (f.app U))

lemma middleZero {C : Type*} [Category* C] [Abelian C] {A B D E F : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : E ⟶ F}
    (h : ClassicalFiveTerms a b c d) (hb : IsZero B) (he : IsZero E) : IsZero D :=
  h.exact_g_d.isZero_of_both_zeros (hb.eq_of_src _ _) (he.eq_of_tgt _ _)

lemma firstZero {C : Type*} [Category* C] [Abelian C] {A B D E F : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : E ⟶ F}
    (h : ClassicalFiveTerms a b c d) (hb : IsZero B) : IsZero A := by
  have := h.mono
  exact IsZero.of_mono a hb

lemma descent (f : Y ⟶ X) [IsIso (Leray.structureMap f)]
    (h : Subsingleton ((cohomology (X := Y) ⊤ 1).obj (unit Y))) :
    Subsingleton ((cohomology (X := X) ⊤ 1).obj (unit X)) := by
  obtain ⟨L,E,_⟩ := SchemeFoundations.AcyclicPushforwardCohomology.leray f ⊤
  obtain ⟨d,hd⟩ := Leray.pullback f ⊤ L E
  apply ModuleCat.isZero_iff_subsingleton.mp
  refine firstZero hd (ModuleCat.isZero_iff_subsingleton.mpr ?_)
  change Subsingleton ((cohomology (f ⁻¹ᵁ ⊤) 1).obj (unit Y))
  rwa [Scheme.Hom.preimage_top]

lemma sectionsZero (f : Y ⟶ X) [IsIso (Leray.structureMap f)]
    (h : Subsingleton ((cohomology (X := Y) ⊤ 1).obj (unit Y)))
    (h₂ : Subsingleton ((cohomology (X := X) ⊤ 2).obj (unit X))) :
    IsZero ((sections (⊤ : X.Opens)).obj ((higherDirectImage f 1).obj (unit Y))) := by
  obtain ⟨L,E,_⟩ := SchemeFoundations.AcyclicPushforwardCohomology.leray f ⊤
  obtain ⟨d,hd⟩ := Leray.pullback f ⊤ L E
  refine middleZero hd ?_ (ModuleCat.isZero_iff_subsingleton.mpr h₂)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton ((cohomology (f ⁻¹ᵁ ⊤) 1).obj (unit Y))
  rwa [Scheme.Hom.preimage_top]

lemma baseChange {a : T ⟶ Y} {b : T ⟶ S} {f : Y ⟶ X} {g : S ⟶ X}
    (sq : IsPullback a b f g) [IsProper f] [Flat g] :
    Nonempty ((Scheme.Modules.pullback g).obj ((higherDirectImage f 1).obj (unit Y)) ≅
      (higherDirectImage b 1).obj (unit T)) := by
  have := Leray.flatImages sq _ (unit_isQuasicoherent Y) 1
  exact ⟨asIso (comparisonValueOnSquare sq 1 (unit Y)) ≪≫
    (higherDirectImage b 1).mapIso (pullbackUnitIso a)⟩

lemma affineZero {A : CommRingCat.{u}} (b : T ⟶ Spec A) [IsProper b]
    (h : IsZero ((higherDirectImage b 1).obj (unit T))) :
    Subsingleton ((cohomology (X := T) ⊤ 1).obj (unit T)) := by
  have := QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨L,E,hi,_⟩ := Leray.localization.2.2 b _ (unit_isQuasicoherent T)
  have hz := ((sections (⊤ : (Spec A).Opens)).map_isZero h).of_iso
    (asIso ((columnEdgeValue b ⊤ L E 1).app (unit T)))
  have hh := ModuleCat.isZero_iff_subsingleton.mp hz
  change Subsingleton ((cohomology (b ⁻¹ᵁ ⊤) 1).obj (unit T)) at hh
  rwa [Scheme.Hom.preimage_top] at hh

lemma finiteSupport (M : X.Modules) (D : Set X) (hd : D.Finite)
    (hc : ∀ x ∈ D, IsClosed ({x} : Set X))
    (h : ∀ U : X.Opens, Disjoint (U : Set X) D → Subsingleton Γ(M,U))
    (ht : Subsingleton Γ(M,⊤)) : IsZero M := by
  have zero (U : X.Opens) (s : Γ(M,U)) : s = 0 := by
    have cl : IsClosed (D ∩ U : Set X) := by
      rw [← Set.biUnion_of_singleton (D ∩ U : Set X)]
      exact (hd.inter_of_left _).isClosed_biUnion fun x hx => hc x hx.1
    let V : X.Opens := ⟨_, cl.isOpen_compl⟩
    let W : Bool → X.Opens := fun i => if i then U else V
    let t : ∀ i, Γ(M,W i) := fun i => by cases i; exact 0; exact s
    let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
    have cov : ⊤ ≤ iSup W := by
      intro x _
      by_cases hx : x ∈ U
      · exact (le_iSup W true : W true ≤ _) hx
      · exact (le_iSup W false : W false ≤ _) (show x ∈ V from fun e => hx e.2)
    have compat : TopCat.Presheaf.IsCompatible F.obj W t := by
      intro i j
      by_cases e : i = j
      · subst j
        congr 2
      have := h (W i ⊓ W j) (by
        rw [Set.disjoint_left]
        intro x hx hxD
        cases i <;> cases j
        · contradiction
        · exact (show x ∈ V from hx.1) ⟨hxD,hx.2⟩
        · exact (show x ∈ V from hx.2) ⟨hxD,hx.1⟩
        · contradiction)
      exact Subsingleton.elim _ _
    obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top) cov t compat
    have e : a = 0 := Subsingleton.elim _ _
    have he := ha true
    rw [e, map_zero] at he
    exact he.symm
  rw [IsZero.iff_id_eq_zero]
  apply (Scheme.Modules.toPresheaf X).map_injective
  ext U s
  exact (zero U _).trans (zero U _).symm

lemma offSupport (f : Y ⟶ X) [IsProper f] (U : X.Opens) [IsIso (f ∣_ U)] :
    Subsingleton Γ((higherDirectImage f 1).obj (unit Y),U) := by
  let M := (higherDirectImage f 1).obj (unit Y)
  obtain ⟨e⟩ := baseChange (isPullback_morphismRestrict f U).flip
  have := unit_isQuasicoherent (f ⁻¹ᵁ U).toScheme
  have hz := (ZCoh.acyclicity.2 (f ∣_ U) (unit _) 1 (by decide)).of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ e)
  have hs := ModuleCat.isZero_iff_subsingleton.mp ((sections ⊤).map_isZero hz)
  change Subsingleton Γ(M.restrict U.ι,⊤) at hs
  have hb := (ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι ⊤).hom).2
  have h : Subsingleton Γ(M,U.ι ''ᵁ ⊤) := hb.subsingleton
  rwa [Scheme.Opens.ι_image_top] at h

open TopologicalSpace IsLocalRing
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)
open private orderDim genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private map_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private fromSpecStalk_flat from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private chainNormal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps

theorem supportedZero [IsNoetherian X] (f : Y ⟶ X) (hf : IsModification f)
    (hn : isNormal X) (hd : schemeDimension X = 2)
    (ht : IsZero ((sections (⊤ : X.Opens)).obj ((higherDirectImage f 1).obj (unit Y)))) :
    IsZero ((higherDirectImage f 1).obj (unit Y)) := by
  have := hf.2.2.1
  have e := ExceptionalSet.exceptional f hf hn hd
  refine finiteSupport _ _ e.1 (fun x hx => (e.2.1 x hx).1) ?_
    (ModuleCat.isZero_iff_subsingleton.mp ht)
  intro U hu
  have := e.2.2.2 U (by
    intro x hx
    by_contra h
    exact Set.disjoint_left.mp hu hx h)
  exact offSupport f U

theorem globalCriterion : Specs.GeoVolumeTwo.RationalLocal.globalCriterion.{u} := by
  intro X _ _ hn hd h h₂ Y f hf
  have := structureIso f (ExceptionalSet.pushforward f hf.1 hn)
  exact supportedZero f hf.1 hn hd (sectionsZero f (h Y f hf) h₂)

open ContractedInjection

lemma chainModification [IsIntegral X] [IsNoetherian X] (models : HasFiniteSurfaceModels X)
    {z : X} (hne : genericPoint X ≠ z) {b : Bool} {f : Y ⟶ X} {n C}
    (c : PointChain X {z} b Y f n C) (hb : b = true) : IsModification f := by
  induction c with
  | nil => exact ⟨inferInstance,inferInstance,inferInstance,.refl _⟩
  | ordinary => contradiction
  | @normalized Y f n C prev p hc hp hi ih =>
    have hf := ih rfl
    have := hf.2.1
    have := hf.2.2.1
    have := noeth f
    obtain ⟨hdom,_⟩ := genericIso f hf.2.2.2
    have ne : genericPoint Y ≠ p := by
      intro e
      apply hne
      rw [← map_genericPoint f,e]
      exact hp
    have hm := comp (blow p hc ne) hf
    have := (models _ _ hm).2
    exact comp (ContractedInjection.norm _).1 hm
  | @transport b Y f n C prev Z e ih =>
    have hf := ih hb
    have := hf.2.1
    have := IsIntegral.of_isIso e.inv
    exact comp (viaOpen e.hom (𝟙 Z)) hf

lemma factorModification [IsIntegral X] [IsIntegral T] [IsIntegral Y]
    (r : T ⟶ Y) (f : Y ⟶ X) [IsProper f] [IsProper (r ≫ f)]
    (U : X.Opens) [Nonempty U] [IsIso (f ∣_ U)] [IsIso ((r ≫ f) ∣_ U)] :
    IsModification r := by
  have := IsProper.of_comp r f
  have hi : IsIso ((r ≫ f) ∣_ U) := inferInstance
  rw [morphismRestrict_comp] at hi
  let V := f ⁻¹ᵁ U
  have : IsIso (r ∣_ V) := IsIso.of_isIso_comp_right _ (f ∣_ U)
  have : Nonempty V := Nonempty.map (inv (f ∣_ U)) ‹Nonempty U›
  have : Nonempty (r ⁻¹ᵁ V) := Nonempty.map (inv (r ∣_ V)) ‹Nonempty V›
  have := Opens.isDominant_ι (V.2.dense (Set.nonempty_coe_sort.mp ‹Nonempty V›))
  have := Opens.isDominant_ι ((r ⁻¹ᵁ V).2.dense (Set.nonempty_coe_sort.mp ‹Nonempty (r ⁻¹ᵁ V)›))
  have : IsDominant ((r ⁻¹ᵁ V).ι ≫ r) := by rw [← morphismRestrict_ι]; infer_instance
  have : IsOpenImmersion ((r ⁻¹ᵁ V).ι ≫ r) := by rw [← morphismRestrict_ι]; infer_instance
  exact viaOpen r (r ⁻¹ᵁ V).ι

lemma nonGeneric [IsIntegral X] (hd : schemeDimension X = 2) (z : X)
    (hc : IsClosed ({z} : Set X)) : genericPoint X ≠ z := by
  intro e
  have all (x : X) : x = z := (genericPoint_specializes x).mem_closed hc e
  have : Subsingleton X := ⟨fun a b => (all a).trans (all b).symm⟩
  have h : Order.krullDim X ≤ 0 := Order.krullDim_nonpos_of_subsingleton
  rw [orderDim hd] at h
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 0) h

lemma localSequence (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (hd : ringDimension A = 2)
    (models : HasFiniteSurfaceModels (Spec A)) (f : Y ⟶ Spec A)
    (hf : IsNormalModification f) :
    ∃ (T : Scheme.{u}) (b : T ⟶ Spec A) (n : ℕ),
      PointSequence (Spec A) {closedPoint A} true T b n ∧ IsModification b ∧
      ∃ r : T ⟶ Y, r ≫ f = b ∧ IsModification r := by
  have hn : isNormal (Spec A) := by
    intro x
    have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal)
      x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv
      (Spec.stalkIso A x).commRingCatIsoToRingEquiv.symm⟩
  have d : schemeDimension (Spec A) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hd
  have hc := isClosed_singleton_closedPoint A
  have ne := nonGeneric d (closedPoint A) hc
  obtain ⟨T,b,n,seq,r,hr⟩ := SURA10.dominateNormal _ f hf hn d models rfl
  have seq' : PointSequence (Spec A) {closedPoint A} true T b n := by
    have hm : Set.MapsTo (𝟙 (Spec A) : Spec A ⟶ Spec A)
        (f '' contractedCurves f) {closedPoint A} := by
      rintro _ ⟨y,hy,rfl⟩
      exact ((specializes_closedPoint (f y)).mem_closed hy.2 (Set.mem_singleton _)
        : closedPoint A = f y).symm
    simpa using SURA10.extendSequence (n := 0) ⟨_,.nil true⟩ hm seq
  have hb := chainModification models ne seq'.choose_spec rfl
  refine ⟨T,b,n,seq',hb,r,hr,?_⟩
  have := hf.1.2.1
  have := hf.1.2.2.1
  have := hb.2.1
  subst b
  have := hb.2.2.1
  let U : (Spec A).Opens := ⟨_,hc.isOpen_compl⟩
  have : Nonempty U := ⟨⟨_,ne⟩⟩
  have := ((ExceptionalSet.punctured A hd f hf.1).2 U (fun h => h rfl)).1
  have := ((ExceptionalSet.punctured A hd _ hb).2 U (fun h => h rfl)).1
  exact factorModification r f U

theorem localCriterion : Specs.GeoVolumeTwo.RationalLocal.localCriterion.{u} := by
  intro X _ _ hn pres van z hc hd
  have ne : genericPoint X ≠ z := by
    intro e
    have d : ringKrullDim (X.presheaf.stalk z) = 2 := hd
    rw [ringKrullDim_stalk_eq_coheight, ← e, show genericPoint X = ⊤ from rfl,
      Order.coheight_top] at d
    exact (by decide : ¬ (0 : WithBot ℕ∞) = 2) d
  have := (hn z).2
  refine ⟨inferInstance,inferInstance,this,hd,?_⟩
  intro Y f hf
  obtain ⟨T,b,n,seq,hb,r,_,hr⟩ := localSequence _ hd
    (SurfaceModels.localRing X pres z).2 f hf
  obtain ⟨W,q,cs,⟨j,sq⟩,_⟩ := GlobalSteps.globalize hn z hc seq
  have hq := chainModification (SurfaceModels.models X pres) ne cs.choose_spec rfl
  have hz := van W q ⟨hq,(chainNormal hn cs.choose_spec rfl).2⟩
  have := hq.2.2.1
  have := fromSpecStalk_flat X z
  obtain ⟨e⟩ := baseChange sq
  have hl := ((Scheme.Modules.pullback (X.fromSpecStalk z)).map_isZero hz).of_iso e.symm
  have := hb.2.2.1
  have := hf.1.2.2.1
  have := noeth f
  have := structureIso r (ExceptionalSet.pushforward r hr hf.2)
  exact descent r (affineZero b hl)

end GeoVolumeTwo.RationalLocal
